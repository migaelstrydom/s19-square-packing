/* sqcheck.c -- standalone checker for the certificates (traces) of src/sqx.c.
 *
 * Written from proof/CERTIFICATE.md alone; "§n" below refers to its sections.
 * Usage:  sqcheck [-r o:k:lo:hi,...] [-l LEAFFILE] INSTANCE [TRACE|-]
 * Prints "ACCEPT INFEASIBLE" or "ACCEPT OPEN leaves=N" plus a "STATS" line and exits 0,
 * or prints a line starting with "REJECT" and exits non-zero (§9, §11).
 * No floating point is used anywhere.  Build:  cc -O2 -Wall -Wextra -o sqcheck sqcheck.c
 */
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t i64;
typedef uint64_t u64;
typedef __int128 i128;
typedef unsigned __int128 u128;

#define K22 ((i64)1 << 22)
#define K23 ((i64)1 << 23)
#define MAXO 20           /* owners (§1.1) */
#define MAXL 24           /* half-planes per row list (§3.1) */
#define MAXROWS (1 << 24) /* resource limit: rows per owner */

/* A half-plane a*X + b*Y <= q with |a|,|b| <= 2^20, (a,b) != 0, |q| <= 2^62 (§3.1). */
typedef struct { i64 a, b, q; } HP;

/* A row (§3): angle interval [ka,kb], list L, and the derived integers of §3.2. */
typedef struct Row {
    i64 ka, kb;
    i64 ux, uy, uu, R, W; /* §3.2; |ux|,|uy| <= 2^22, uu <= 2^45, R < 2^54, W < 2^32 */
    int cached;           /* cache of sup(L; n_t) along the row's own core normals ... */
    int def[4];           /* ... (valid iff cached; reset whenever L changes) */
    i64 own[4];
    unsigned char hint[4]; /* pair index where sup_below last succeeded for nA_t (speed only) */
    int n;
    HP L[MAXL];
    struct Row *next;     /* free list */
} Row;

/* The state of a node (§3.1): for each owner an ordered list of rows. */
typedef struct { int n[MAXO], cap[MAXO]; Row **r[MAXO]; } State;

/* ---------------------------------------------------------------- globals, errors */
static int NO;
static i64 LG;
static i64 klo[MAXO], khi[MAXO];
static int npieces[MAXO], nhp[MAXO][3];
static HP piece[MAXO][3][8];

static State S;                                   /* the current node */
static int cur_tag = -2; /* tag of the record being read; -1: between records; -2: header/input */
static u64 nrec, nbytes, ncut, nkill, nhalve, nnodes, ndead, nopen;
static FILE *leaf_f;
static const char *leaf_name;

__attribute__((noreturn, format(printf, 1, 2)))
static void fail(const char *fmt, ...)
{
    va_list ap;
    static const char *names[16] = {"?", "PUSH", "WCAP", "WEMPTY", "CUT", "KILL", "HALVE", "BRPOS",
                                    "BCAP", "BEMPTY", "CLIPEND", "BRROWS", "DEAD", "OPEN", "ABORT", "END"};
    if (cur_tag == -2) printf("REJECT header/input: ");
    else if (cur_tag == -1) printf("REJECT record %llu: ", (unsigned long long)nrec + 1);
    else printf("REJECT record %llu (%s): ", (unsigned long long)nrec, cur_tag < 16 ? names[cur_tag] : "?");
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    if (nbytes) printf(" [trace byte %llu]", (unsigned long long)nbytes);
    printf("\n");
    fflush(stdout);
    if (leaf_f) { fclose(leaf_f); remove(leaf_name); } /* no partial leaf file */
    exit(2);
}

static void *xrealloc(void *p, size_t n)
{
    void *q = realloc(p, n);
    if (!q) fail("out of memory");
    return q;
}

/* ---------------------------------------------------------------- arithmetic (§2) */
/* ceil(num/d) for d > 0, num any sign; stores it and returns 1 iff |result| <= 2^61 (§4). */
static int ceil_div_capped(i128 num, i64 d, i64 *out)
{
    i128 q = num / d;                  /* truncates toward zero */
    if (num % d != 0 && num > 0) q++;  /* for num < 0 truncation already is the ceiling */
    if (q > ((i128)1 << 61) || q < -((i128)1 << 61)) return 0;
    *out = (i64)q;
    return 1;
}

/* floor(sqrt(N)) exactly, by Newton's method from above.  Requires N < 2^126 (callers pass at most 2^77). */
static u128 isqrt(u128 N)
{
    if (N >> 126) fail("internal: isqrt range");
    if (N < 2) return N;
    int bits = 0;
    while (bits < 128 && (N >> bits) != 0) bits++;
    u128 x = (u128)1 << ((bits + 1) / 2);   /* x >= sqrt(N) */
    for (;;) {
        u128 y = (x + N / x) / 2;
        if (y >= x) break;
        x = y;
    }
    if (x * x > N || (x + 1) * (x + 1) <= N) fail("internal: isqrt");
    return x;
}

static void dir(i64 k, i64 *x, i64 *y)  /* §2, 0 <= k <= 2^23 */
{
    if (k <= K22) { *x = K22; *y = k; } else { *x = K23 - k; *y = K22; }
}

/* n_t = rot^t(u), rot(x,y) = (-y,x) (§3.2). */
static void normal(i64 ux, i64 uy, int t, i64 *nx, i64 *ny)
{
    switch (t) {
    case 0: *nx = ux; *ny = uy; break;
    case 1: *nx = -uy; *ny = ux; break;
    case 2: *nx = -ux; *ny = -uy; break;
    default: *nx = uy; *ny = -ux; break;
    }
}

/* ---------------------------------------------------------------- support bounds (§4) */
/* List bound sup(L; v) over all cyclically adjacent pairs (L[t-1], L[t]).
 * Returns 1 and stores it if some pair is valid, else 0 ("undefined").
 * Ranges: |v| components <= 2^23, so |d| <= 2^41, |c1|,|c2| <= 2^44, |num| <= 2^107.
 * The test of V (§5) uses sup_below() below, which decides "sup < T" identically. */
static int sup(const HP *L, int m, i64 vx, i64 vy, i64 *out)
{
    int ok = 0;
    i64 best = 0;
    for (int t = 0; t < m; t++) {
        const HP *h1 = &L[t == 0 ? m - 1 : t - 1], *h2 = &L[t];
        i64 c1 = vx * h2->b - vy * h2->a;
        if (c1 < 0) continue;
        i64 c2 = h1->a * vy - h1->b * vx;
        if (c2 < 0) continue;
        i64 d = h1->a * h2->b - h1->b * h2->a;
        if (d <= 0) continue;
        i64 r;
        if (!ceil_div_capped((i128)c1 * h1->q + (i128)c2 * h2->q, d, &r)) continue;
        if (!ok || r < best) best = r;
        ok = 1;
    }
    *out = best;
    return ok;
}

/* "sup(L; v) is defined and sup(L; v) < T", decided exactly like sup() but without division:
 * for d > 0,  ceil(num/d) < T  <=>  num <= (T-1)*d,  and the cap |ceil(num/d)| <= 2^61 of §4 is
 * -(2^61+1)*d < num <= 2^61*d.  (|T| <= 2^64, d <= 2^41: all products fit in 128 bits.)
 * Since the min over pairs is < T iff some valid pair is < T, this equals the test on sup(),
 * and the order in which the pairs are tried does not matter: the scan starts at *hint (the
 * pair that succeeded last time for this slot; speed only) and stores the successful pair. */
static inline int sup_below(const HP *L, int m, i64 vx, i64 vy, i128 T, unsigned char *hint)
{
    const i128 cap = (i128)1 << 61;
    int t = *hint < m ? *hint : 0;
    for (int i = 0; i < m; i++, t = (t + 1 == m) ? 0 : t + 1) {
        const HP *h1 = &L[t == 0 ? m - 1 : t - 1], *h2 = &L[t];
        i64 c1 = vx * h2->b - vy * h2->a;
        if (c1 < 0) continue;
        i64 c2 = h1->a * vy - h1->b * vx;
        if (c2 < 0) continue;
        i64 d = h1->a * h2->b - h1->b * h2->a;
        if (d <= 0) continue;
        i128 num = (i128)c1 * h1->q + (i128)c2 * h2->q;
        if (num <= (T - 1) * d && num <= cap * d && num > -(cap + 1) * d) {
            if (*hint != t) *hint = (unsigned char)t;
            return 1;
        }
    }
    return 0;
}

/* sup(L; n_t) along the row's own core normals, cached until L changes. */
static void own_cache(Row *B)
{
    if (B->cached) return;
    for (int t = 0; t < 4; t++) {
        i64 nx, ny;
        normal(B->ux, B->uy, t, &nx, &ny);
        B->def[t] = sup(B->L, B->n, nx, ny, &B->own[t]);
    }
    B->cached = 1;
}

/* ---------------------------------------------------------------- rows (§3.2) */
static Row *free_rows;

static Row *row_new(void)
{
    Row *r = free_rows;
    if (r) free_rows = r->next;
    else if (!(r = malloc(sizeof *r))) fail("out of memory");
    r->cached = 0;
    memset(r->hint, 0, sizeof r->hint);
    return r;
}

static void row_free(Row *r) { r->next = free_rows; free_rows = r; }

/* Derived integers of §3.2, exactly as specified.  0 <= ka < kb <= 2^23. */
static void derive(Row *r)
{
    i64 km = r->ka + (r->kb - r->ka) / 2;
    dir(km, &r->ux, &r->uy);
    r->uu = r->ux * r->ux + r->uy * r->uy;         /* <= 2^45 */
    for (int end = 0; end < 2; end++) {
        i64 ex, ey;
        dir(end ? r->kb : r->ka, &ex, &ey);
        i64 ee = ex * ex + ey * ey;                  /* <= 2^45 */
        i64 s = (i64)isqrt((u128)ee << 32);          /* <= 2^39 */
        i64 dot = r->ux * ex + r->uy * ey;           /* >= 0, <= 2^45 */
        i64 crs = r->ux * ey - r->uy * ex;
        if (crs < 0) crs = -crs;
        if (dot + crs <= 0) fail("internal: dot+crs");
        i64 rc = (i64)(((u128)r->uu * (u128)s << 15) / (u128)(dot + crs)); /* num < 2^100 */
        i64 wc = (i64)(((u128)(ex + ey) << 47) / (u128)(s + 1));          /* num < 2^71 */
        if (end == 0 || rc < r->R) r->R = rc;
        if (end == 0 || wc < r->W) r->W = wc;
    }
}

static HP wall(const Row *r, int m)  /* §3.2 wall half-planes */
{
    HP w[4] = {{0, -1, -r->W}, {1, 0, LG - r->W}, {0, 1, LG - r->W}, {-1, 0, -r->W}};
    return w[m];
}

/* ---------------------------------------------------------------- trace reading (§6) */
static FILE *tin;
static unsigned char buf[1 << 22];
static size_t bpos, blen;

static int getb(void)
{
    if (bpos == blen) {
        blen = fread(buf, 1, sizeof buf, tin);
        bpos = 0;
        if (blen == 0) {
            if (ferror(tin)) fail("read error");
            return -1;
        }
    }
    nbytes++;
    return buf[bpos++];
}

/* Unsigned LEB128: at most 10 bytes, < 2^64, canonical. */
static u64 rd_u(void)
{
    u64 v = 0;
    for (int i = 0; i < 10; i++) {
        int c = getb();
        if (c < 0) fail("trace ends inside a field");
        if (i == 9 && c > 1) fail("varint overflows 64 bits or is longer than 10 bytes");
        v |= (u64)(c & 0x7f) << (7 * i);
        if (!(c & 0x80)) {
            if (c == 0 && i > 0) fail("non-canonical varint");
            return v;
        }
    }
    return v; /* not reached */
}

static i64 rd_s(void)  /* zigzag */
{
    u64 u = rd_u();
    return (i64)((u >> 1) ^ (0 - (u & 1)));
}

static int rd_idx(u64 limit, const char *what)  /* an index field that must be < limit */
{
    u64 v = rd_u();
    if (v >= limit) fail("%s = %llu out of range (limit %llu)", what, (unsigned long long)v,
                         (unsigned long long)limit);
    return (int)v;
}

static HP rd_hp(void)  /* a b q of a CUT, checked against §3.1 */
{
    HP h;
    h.a = rd_s(); h.b = rd_s(); h.q = rd_s();
    i64 c20 = (i64)1 << 20, c62 = (i64)1 << 62;
    if (h.a < -c20 || h.a > c20 || h.b < -c20 || h.b > c20 || (h.a == 0 && h.b == 0) ||
        h.q < -c62 || h.q > c62)
        fail("half-plane coefficients out of range");
    return h;
}

enum { PUSH = 1, WCAP, WEMPTY, CUT, KILL, HALVE, BRPOS, BCAP, BEMPTY, CLIPEND, BRROWS,
       DEAD, OPEN, ABORT, END };

static int rd_tag(void)
{
    int c = getb();
    if (c < 0) { cur_tag = -1; fail("trace ends early (before END)"); }
    nrec++;
    cur_tag = c;
    if (c < PUSH || c > END) fail("unknown tag %d", c);
    return c;
}

/* ---------------------------------------------------------------- CAP (§7.1) */
/* L = CAP(L, s, e, c, drops); s, e already read; nd and drops are read here. */
static void apply_cap(Row *r, u64 s64, u64 e64, HP c)
{
    int n = r->n;
    if (s64 >= (u64)n || e64 >= (u64)n) fail("CAP: s/e out of range");
    int s = (int)s64, e = (int)e64;
    int len = ((e - s) % n + n) % n + 1;
    if (len > n - 1) fail("CAP: len %d > n-1", len);
    int m = n - len + 2;
    if (m > MAXL) fail("CAP: list longer than %d", MAXL);
    HP T[MAXL];
    int t = 0;
    for (int x = (e + 1) % n; x != s; x = (x + 1) % n) T[t++] = r->L[x];
    T[t++] = c;
    T[t++] = r->L[e];
    u64 nd = rd_u();
    if (nd > 24) fail("CAP: nd > 24");
    for (u64 k = 0; k < nd; k++) {
        int d = rd_idx((u64)m, "drop index");
        if (m < 4) fail("CAP: drop would leave fewer than 3 half-planes");
        memmove(&T[d], &T[d + 1], (size_t)(m - d - 1) * sizeof(HP));
        m--;
    }
    memcpy(r->L, T, (size_t)m * sizeof(HP));
    r->n = m;
    r->cached = 0;
}

/* "sup(L; (-a,-b)) defined and < -q": no point of L satisfies (a,b,q) (§7.2, §7.4). */
static int is_empty_with(const Row *r, HP c)
{
    i64 s;
    return sup(r->L, r->n, -c.a, -c.b, &s) && s < -c.q;
}

/* ---------------------------------------------------------------- building rows (§7.2) */
/* Returns the built row if PUSHed, NULL if discarded by WEMPTY. */
static Row *build(i64 ka, i64 kb, const HP *L0, int n0)
{
    Row *r = row_new();
    r->ka = ka; r->kb = kb;
    derive(r);
    memcpy(r->L, L0, (size_t)n0 * sizeof(HP));
    r->n = n0;
    for (;;) {
        int tag = rd_tag();
        if (tag == PUSH) return r;
        if (tag == WCAP) {
            int m = rd_idx(4, "wall m");
            u64 s = rd_u(), e = rd_u();
            apply_cap(r, s, e, wall(r, m));
        } else if (tag == WEMPTY) {
            int m = rd_idx(4, "wall m");
            if (!is_empty_with(r, wall(r, m))) fail("WEMPTY: emptiness test fails");
            row_free(r);
            return NULL;
        } else {
            fail("record %d while building a row", tag);
        }
    }
}

static void ensure_cap(State *st, int o, int need)
{
    if (need > MAXROWS) fail("resource limit: more than %d rows", MAXROWS);
    if (need <= st->cap[o]) return;
    int c = st->cap[o] ? st->cap[o] : 16;
    while (c < need) c *= 2;
    st->r[o] = xrealloc(st->r[o], (size_t)c * sizeof(Row *));
    st->cap[o] = c;
}

static void append(State *st, int o, Row *r)
{
    ensure_cap(st, o, st->n[o] + 1);
    st->r[o][st->n[o]++] = r;
}

/* ---------------------------------------------------------------- the overlap test (§5) */
/* Verifies V(A, Q, j) against every current row of owner j; rejects if it fails. */
static void check_V(const Row *A, const HP *Q, int nq, int j)
{
    i64 nA[4][2], hqA[4];
    unsigned char qhint[4] = {0, 0, 0, 0};
    for (int t = 0; t < 4; t++) {
        normal(A->ux, A->uy, t, &nA[t][0], &nA[t][1]);
        if (!sup(Q, nq, -nA[t][0], -nA[t][1], &hqA[t])) fail("V fails: sup(Q; -nA_t) undefined, t=%d", t);
    }
    for (int k = 0; k < S.n[j]; k++) {
        Row *B = S.r[j][k];
        own_cache(B);
        i64 dt = A->ux * B->ux + A->uy * B->uy, cr = A->ux * B->uy - A->uy * B->ux;
        i64 D = (dt < 0 ? -dt : dt) + (cr < 0 ? -cr : cr);         /* <= 2^46 */
        i128 sB = (i128)B->R * D / B->uu;                           /* R*D < 2^101, >= 0 */
        i128 sA = (i128)A->R * D / A->uu;
        /* sup(L_B; nA_t) + hqA_t < R_A + sB, written as sup(L_B; nA_t) < R_A + sB - hqA_t */
        for (int t = 0; t < 4; t++)                                 /* normals of A */
            if (!sup_below(B->L, B->n, nA[t][0], nA[t][1], (i128)A->R + sB - hqA[t], &B->hint[t]))
                fail("V fails for row %d of owner %d, normal of A t=%d", k, j, t);
        /* sup(L_B; nB_t) + sup(Q; -nB_t) < R_B + sA, as sup(Q; -nB_t) < R_B + sA - sup(L_B; nB_t) */
        for (int t = 0; t < 4; t++) {                               /* normals of B */
            i64 nx, ny;
            normal(B->ux, B->uy, t, &nx, &ny);
            if (!B->def[t] || !sup_below(Q, nq, -nx, -ny, (i128)B->R + sA - B->own[t], &qhint[t]))
                fail("V fails for row %d of owner %d, normal of B t=%d", k, j, t);
        }
    }
}

/* ---------------------------------------------------------------- node records (§7.3) */
static void do_cut(void)
{
    int i = rd_idx((u64)NO, "owner i");
    int k = rd_idx((u64)S.n[i], "row k");
    int j = rd_idx((u64)NO, "owner j");
    if (j == i) fail("CUT: j == i");
    u64 s = rd_u(), e = rd_u();
    HP c = rd_hp();
    Row *A = S.r[i][k];
    int n = A->n;
    if (s >= (u64)n || e >= (u64)n) fail("CUT: s/e out of range");
    int len = (((int)e - (int)s) % n + n) % n + 1;
    if (len > n - 1) fail("CUT: len > n-1");
    HP Q[MAXL + 1];                                  /* len + 2 <= n + 1 <= 25 entries */
    int nq = 0;
    for (int t = -1; t < len; t++) Q[nq++] = A->L[(((int)s + t) % n + n) % n];
    Q[nq++] = (HP){-c.a, -c.b, -c.q};
    check_V(A, Q, nq, j);
    apply_cap(A, s, e, c);
    ncut++;
}

static void do_kill(void)
{
    int i = rd_idx((u64)NO, "owner i");
    int k = rd_idx((u64)S.n[i], "row k");
    int j = rd_idx((u64)NO, "owner j");
    if (j == i) fail("KILL: j == i");
    Row *A = S.r[i][k];
    check_V(A, A->L, A->n, j);
    row_free(A);
    S.r[i][k] = S.r[i][--S.n[i]];                    /* last row moves into position k */
    nkill++;
}

static void do_halve(void)
{
    int i = rd_idx((u64)NO, "owner i");
    int pos = rd_idx((u64)S.n[i], "pos");
    Row *A = S.r[i][pos];
    if (A->kb - A->ka < 2) fail("HALVE: kb - ka < 2");
    i64 km = A->ka + (A->kb - A->ka) / 2;
    Row *b[2];
    b[0] = build(A->ka, km, A->L, A->n);
    b[1] = build(km, A->kb, A->L, A->n);
    int np = (b[0] != NULL) + (b[1] != NULL), n = S.n[i];
    ensure_cap(&S, i, n - 1 + np);
    Row **r = S.r[i];
    memmove(&r[pos + np], &r[pos + 1], (size_t)(n - pos - 1) * sizeof(Row *));
    int t = pos;
    for (int h = 0; h < 2; h++) if (b[h]) r[t++] = b[h];
    S.n[i] = n - 1 + np;
    row_free(A);
    nhalve++;
}

/* ---------------------------------------------------------------- branching (§7.4) */
/* Deep copy of src into dst; for owner `only` only rows [lo, hi) are copied. */
static void copy_state(State *dst, const State *src, int only, int lo, int hi)
{
    memset(dst, 0, sizeof *dst);
    for (int o = 0; o < NO; o++) {
        int a = o == only ? lo : 0, b = o == only ? hi : src->n[o];
        for (int k = a; k < b; k++) {
            Row *r = row_new();
            *r = *src->r[o][k];
            append(dst, o, r);
        }
    }
}

static void free_state(State *st)
{
    for (int o = 0; o < NO; o++) {
        for (int k = 0; k < st->n[o]; k++) row_free(st->r[o][k]);
        free(st->r[o]);
    }
    memset(st, 0, sizeof *st);
}

/* The clip batch of a BRPOS child: BCAP/BEMPTY ... CLIPEND for owner o with half-plane c. */
static void clip_batch(int o, HP c)
{
    int n = S.n[o], next = 0;
    char *dead = calloc((size_t)n + 1, 1);
    if (!dead) fail("out of memory");
    for (;;) {
        int tag = rd_tag();
        if (tag == CLIPEND) break;
        if (tag != BCAP && tag != BEMPTY) fail("record %d inside a clip batch", tag);
        int k = rd_idx((u64)n, "batch row k");
        if (k < next) fail("batch row indices not strictly increasing");
        next = k + 1;
        if (tag == BCAP) {
            u64 s = rd_u(), e = rd_u();
            apply_cap(S.r[o][k], s, e, c);
        } else {
            if (!is_empty_with(S.r[o][k], c)) fail("BEMPTY: emptiness test fails");
            dead[k] = 1;
        }
    }
    int m = 0;
    for (int k = 0; k < n; k++) {
        if (dead[k]) row_free(S.r[o][k]);
        else S.r[o][m++] = S.r[o][k];
    }
    S.n[o] = m;
    free(dead);
}

/* ---------------------------------------------------------------- leaves (§7.5, §9) */
static int some_owner_empty(void)
{
    for (int o = 0; o < NO; o++) if (S.n[o] == 0) return 1;
    return 0;
}

static int cmp_ka(const void *x, const void *y)
{
    i64 a = (*(Row *const *)x)->ka, b = (*(Row *const *)y)->ka;
    return (a > b) - (a < b);
}

static void write_leaf(void)
{
    static const int V[8][2] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}, {1, 1}, {-1, -1}, {1, -1}, {-1, 1}};
    fprintf(leaf_f, "LEAF %llu %lld %d\n", (unsigned long long)nopen, (long long)LG, NO);
    for (int o = 0; o < NO; o++) {
        int n = S.n[o];
        i64 mx[8], k0 = K23, k1 = 0;
        for (int v = 0; v < 8; v++) {
            i64 triv = (V[v][0] == V[v][1]) ? 2 * LG : LG; /* trivial bound on K */
            for (int k = 0; k < n; k++) {
                i64 s;
                if (!sup(S.r[o][k]->L, S.r[o][k]->n, V[v][0], V[v][1], &s)) s = triv;
                if (k == 0 || s > mx[v]) mx[v] = s;
            }
        }
        Row **sorted = xrealloc(NULL, (size_t)n * sizeof(Row *));
        memcpy(sorted, S.r[o], (size_t)n * sizeof(Row *));
        qsort(sorted, (size_t)n, sizeof(Row *), cmp_ka);
        i64 cur = sorted[0]->kb, best = 0, g0 = -1, g1 = -1;
        for (int k = 0; k < n; k++) {
            if (sorted[k]->ka < k0) k0 = sorted[k]->ka;
            if (sorted[k]->kb > k1) k1 = sorted[k]->kb;
            if (k == 0) continue;
            if (sorted[k]->ka - cur > best) { best = sorted[k]->ka - cur; g0 = cur; g1 = sorted[k]->ka; }
            if (sorted[k]->kb > cur) cur = sorted[k]->kb;
        }
        free(sorted);
        fprintf(leaf_f, "O %d %d %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n", o, n,
                (long long)-mx[1], (long long)mx[0], (long long)-mx[3], (long long)mx[2],
                (long long)-mx[5], (long long)mx[4], (long long)-mx[7], (long long)mx[6],
                (long long)k0, (long long)k1, (long long)g0, (long long)g1);
    }
    if (ferror(leaf_f)) fail("cannot write leaf file");
}

/* ---------------------------------------------------------------- the tree (§8) */
typedef struct { State st; int brpos, o; HP c1; } Frame;  /* a pending second child */

static void run_tree(void)
{
    Frame *stack = NULL;
    int depth = 0, cap = 0;
    nnodes = 1;
    for (;;) {
        int tag = rd_tag();
        switch (tag) {
        case CUT: do_cut(); continue;
        case KILL: do_kill(); continue;
        case HALVE: do_halve(); continue;
        case DEAD:
            if (!some_owner_empty()) fail("DEAD while every owner has rows");
            ndead++;
            break;
        case OPEN:
            if (some_owner_empty()) fail("OPEN while some owner has no rows");
            nopen++;
            if (leaf_f) write_leaf();
            break;
        case ABORT: fail("ABORT: the engine gave up");
        case BRPOS: case BRROWS: {
            if (depth == cap) {
                cap = cap ? 2 * cap : 16;
                stack = xrealloc(stack, (size_t)cap * sizeof(Frame));
            }
            Frame *f = &stack[depth];
            int o = rd_idx((u64)NO, "owner o");
            if (tag == BRPOS) {
                int d = rd_idx(2, "d");
                i64 X = rd_s(), c62 = (i64)1 << 62;
                if (X < -c62 || X > c62) fail("BRPOS: |X| > 2^62");
                HP c0 = d == 0 ? (HP){1, 0, X} : (HP){0, 1, X};
                copy_state(&f->st, &S, -1, 0, 0);
                f->brpos = 1; f->o = o; f->c1 = (HP){-c0.a, -c0.b, -c0.q};
                depth++;
                nnodes += 2;
                clip_batch(o, c0);
            } else {
                int n = S.n[o];
                if (rd_u() != (u64)n) fail("BRROWS: n differs from the row count");
                if (n < 2) fail("BRROWS: fewer than 2 rows");
                int half = rd_idx((u64)n, "half");
                if (half < 1) fail("BRROWS: half = 0");
                Row **old = xrealloc(NULL, (size_t)n * sizeof(Row *));
                char *seen = calloc((size_t)n, 1);
                if (!seen) fail("out of memory");
                memcpy(old, S.r[o], (size_t)n * sizeof(Row *));
                for (int t = 0; t < n; t++) {
                    int p = rd_idx((u64)n, "perm");
                    if (seen[p]) fail("BRROWS: perm is not a permutation");
                    seen[p] = 1;
                    S.r[o][t] = old[p];
                }
                free(old); free(seen);
                copy_state(&f->st, &S, o, half, n);          /* child 1 keeps new[half..n-1] */
                for (int t = half; t < n; t++) row_free(S.r[o][t]);
                S.n[o] = half;                               /* child 0 keeps new[0..half-1] */
                f->brpos = 0; f->o = o;
                depth++;
                nnodes += 2;
            }
            continue;
        }
        default: fail("record %d not allowed in a node", tag);
        }
        /* a leaf was closed: continue with the most recent pending second child */
        if (depth == 0) { free(stack); return; }
        Frame *f = &stack[--depth];
        free_state(&S);
        S = f->st;
        if (f->brpos) clip_batch(f->o, f->c1);
    }
}

/* ---------------------------------------------------------------- inputs (§1) */
/* Strict decimal integer token: optional '-', 1..19 digits, |value| <= max. */
static int parse_int(const char **p, i64 max, i64 *out)
{
    const char *s = *p;
    int neg = (*s == '-');
    if (neg) s++;
    i64 v = 0;
    int nd = 0;
    while (*s >= '0' && *s <= '9') {
        int d = *s - '0';
        if (++nd > 19 || d > max || v > (max - d) / 10) return 0;
        v = 10 * v + (*s++ - '0');
    }
    if (nd == 0) return 0;
    *out = neg ? -v : v;
    *p = s;
    return 1;
}

static char *inst_text, *inst_pos;

static i64 inst_int(i64 lo, i64 hi, const char *what)
{
    while (*inst_pos == ' ' || *inst_pos == '\t' || *inst_pos == '\n' || *inst_pos == '\r') inst_pos++;
    i64 v;
    const char *p = inst_pos;
    i64 m = hi > -lo ? hi : -lo;
    if (!parse_int(&p, m, &v) || v < lo || v > hi ||
        !(*p == 0 || *p == ' ' || *p == '\t' || *p == '\n' || *p == '\r'))
        fail("instance: bad or out-of-range %s", what);
    inst_pos = (char *)p;
    return v;
}

static void read_instance(const char *path)
{
    FILE *f = fopen(path, "rb");
    if (!f) fail("cannot open instance %s", path);
    size_t cap = 1 << 16, len = 0;
    inst_text = xrealloc(NULL, cap + 1);
    len = fread(inst_text, 1, cap, f);
    if (ferror(f) || (!feof(f) && fgetc(f) != EOF)) fail("instance: unreadable or too large");
    fclose(f);
    inst_text[len] = 0;
    if (strlen(inst_text) != len) fail("instance: NUL byte");
    inst_pos = inst_text;
    i64 c20 = (i64)1 << 20, c62 = (i64)1 << 62;
    LG = inst_int(1, (i64)1 << 36, "LG");
    NO = (int)inst_int(1, MAXO, "NO");
    for (int i = 0; i < NO; i++) {
        npieces[i] = (int)inst_int(1, 3, "np");
        for (int p = 0; p < npieces[i]; p++) {
            nhp[i][p] = (int)inst_int(3, 8, "nh");
            for (int h = 0; h < nhp[i][p]; h++) {
                HP *x = &piece[i][p][h];
                x->a = inst_int(-c20, c20, "a");
                x->b = inst_int(-c20, c20, "b");
                x->q = inst_int(-c62, c62, "q");
                if (x->a == 0 && x->b == 0) fail("instance: (a,b) = (0,0)");
            }
        }
    }
    while (*inst_pos == ' ' || *inst_pos == '\t' || *inst_pos == '\n' || *inst_pos == '\r') inst_pos++;
    if (*inst_pos) fail("instance: trailing data");
    free(inst_text);
}

/* Windows "o:k:lo:hi,..." (§1.2). */
static void parse_windows(const char *arg)
{
    const char *p = arg;
    while (*p) {
        i64 o, lo, hi;
        if (!parse_int(&p, MAXO, &o) || *p++ != ':' || *p++ != 'k' || *p++ != ':' ||
            !parse_int(&p, K23, &lo) || *p++ != ':' || !parse_int(&p, K23, &hi) ||
            (*p != 0 && *p != ','))
            fail("bad -r token");
        if (o < 0 || o >= NO || lo < 0 || !(lo < hi) || hi > K23) fail("-r: window out of range");
        klo[o] = lo; khi[o] = hi;
        if (*p == ',' && *++p == 0) fail("bad -r token");   /* no trailing comma */
    }
}

int main(int argc, char **argv)
{
    const char *rarg = NULL, *inst = NULL, *trace = NULL;
    for (int a = 1; a < argc; a++) {
        if (!strcmp(argv[a], "-r") && a + 1 < argc) rarg = argv[++a];
        else if (!strcmp(argv[a], "-l") && a + 1 < argc) leaf_name = argv[++a];
        else if (!inst) inst = argv[a];
        else if (!trace) trace = argv[a];
        else fail("usage: sqcheck [-r o:k:lo:hi,...] [-l LEAFFILE] INSTANCE [TRACE|-]");
    }
    if (!inst) fail("usage: sqcheck [-r o:k:lo:hi,...] [-l LEAFFILE] INSTANCE [TRACE|-]");
    read_instance(inst);
    for (int i = 0; i < NO; i++) { klo[i] = 0; khi[i] = K23; }
    if (rarg) parse_windows(rarg);
    tin = (!trace || !strcmp(trace, "-")) ? stdin : fopen(trace, "rb");
    if (!tin) fail("cannot open trace %s", trace);
    if (leaf_name && !(leaf_f = fopen(leaf_name, "w"))) fail("cannot open leaf file %s", leaf_name);

    /* header (§6) */
    for (int t = 0; t < 4; t++)
        if (getb() != "SQXT"[t]) fail("bad magic");
    if (rd_u() != 1) fail("header: version");
    if (rd_u() != (u64)NO) fail("header: NO differs from the instance");
    if (rd_u() != (u64)LG) fail("header: LG differs from the instance");
    for (int i = 0; i < NO; i++)
        if (rd_u() != (u64)klo[i] || rd_u() != (u64)khi[i]) fail("header: window of owner %d differs", i);

    /* init (§8): eight angle intervals per piece, built with the trace's wall clips */
    int init_dead = 0;
    for (int i = 0; i < NO && !init_dead; i++) {
        for (int p = 0; p < npieces[i]; p++)
            for (int t = 0; t < 8; t++) {
                i64 a = klo[i] + (khi[i] - klo[i]) * t / 8, b = klo[i] + (khi[i] - klo[i]) * (t + 1) / 8;
                if (b <= a) continue;
                Row *r = build(a, b, piece[i][p], nhp[i][p]);
                if (r) append(&S, i, r);
            }
        if (S.n[i] == 0) init_dead = 1;
    }
    if (init_dead) {                               /* the node must be exactly DEAD */
        if (rd_tag() != DEAD) fail("an owner has no initial rows; expected DEAD");
        nnodes = 1;
        ndead = 1;
    } else {
        run_tree();
    }

    /* END (§8) */
    u64 before = nrec;
    int tag = getb();
    if (tag < 0) { cur_tag = -1; fail("trace ends early (before END)"); }
    nrec++;
    cur_tag = tag;
    if (tag != END) fail("expected END, got tag %d", tag);
    u64 cnt = rd_u(), claim = rd_u();
    if (cnt != before) fail("END: record count %llu, checker counted %llu", (unsigned long long)cnt,
                            (unsigned long long)before);
    if (claim != (nopen ? 1u : 0u)) fail("END: claim %llu is wrong", (unsigned long long)claim);
    if (getb() >= 0) { cur_tag = -1; fail("bytes after END"); }
    if (leaf_f && fclose(leaf_f) != 0) { leaf_f = NULL; fail("cannot write leaf file"); }
    leaf_f = NULL;

    if (nopen) printf("ACCEPT OPEN leaves=%llu\n", (unsigned long long)nopen);
    else printf("ACCEPT INFEASIBLE\n");
    printf("STATS records=%llu bytes=%llu cuts=%llu kills=%llu halves=%llu nodes=%llu leaves=%llu "
           "dead=%llu open=%llu\n",
           (unsigned long long)before, (unsigned long long)nbytes, (unsigned long long)ncut,
           (unsigned long long)nkill, (unsigned long long)nhalve, (unsigned long long)nnodes,
           (unsigned long long)(ndead + nopen), (unsigned long long)ndead, (unsigned long long)nopen);
    return 0;
}
