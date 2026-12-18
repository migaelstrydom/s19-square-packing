/* sqx.c -- exact-verified angle-row propagation for unit squares in a square container.
 *
 * STATE.  Each square ("owner") i has a list of rows.  A row is
 *     an angle interval [dir(ka), dir(kb)]  (integer direction vectors in the first quadrant),
 *     a core: integer direction u inside the interval and integer half-width R,
 *     a convex polygon for the centre, given EXACTLY as integer half-planes a*X + b*Y <= q,
 *     where X, Y are coordinates in units of 2^-G.
 * INVARIANT (for a fixed packing whose square i has its centre in cell i):
 *     for every owner i some row contains the pose of square i (angle mod 90deg in the row's
 *     interval, centre in the row's polygon).
 * Floating point is used ONLY to propose steps and to choose which exact bound to evaluate.
 * Every step that changes the exact state is justified by integer arithmetic:
 *   - core containment (Lemma A): R*(u.e + |u x e|) <= 2^G |u|^2 |e| / 2 at both interval ends,
 *     so a unit square at any angle of the row contains the core square {|<p-c,u>|<=R, |<p-c,u_perp>|<=R};
 *   - wall offset: centre >= W from each wall, W <= 2^G * min_end (cos+sin)/2;
 *   - support bounds: if n = l1*n1 + l2*n2 with l1,l2 >= 0 then max n.c <= l1*q1 + l2*q2 (weak duality),
 *     rounded up; core supports rounded down;
 *   - CUT/KILL of row A against owner j: for the removed set Q and EVERY row B of j and every one of
 *     the 8 core edge normals n:  sup_{P_B} n.c + sup_Q (-n).c < supp_A(n) + supp_B(n),
 *     so the two cores (hence the two squares) overlap for every pose pair: no centre of i lies in Q.
 * CERTIFICATE.  With env TRACE=path (or TRACE=- : trace on stdout, text output moved to stderr) every operation that
 * changes the exact state is written as a compact binary record (format: proof/CERTIFICATE.md) for the independent
 * checker check/sqcheck.c.  Tracing only writes; it does not change any decision of the engine.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <unistd.h>

typedef __int128 i128; typedef unsigned __int128 u128;
#define G 32
#define MDIR (1 << 22)
#define NSCALE (1 << 20)
#define MAXV 24
#define MAXE 14
#define MAXO 20
static const double FIX = 4294967296.0;      /* 2^G */

typedef struct { double x, y; } V2;
typedef struct { int32_t a, b; int64_t q; } HP;         /* a*X + b*Y <= q */
typedef struct {
    int32_t ka, kb;
    int64_t ux, uy, uu, R, W;
    int n; HP h[MAXV]; V2 v[MAXV];                       /* v[i] = h[i-1] ^ h[i]; edge i: v[i]->v[i+1] on h[i] */
    int64_t xs[4];                                       /* exact ceil sup of P along +u, +up, -u, -up */
    double fux, fuy, fr, sup[4];
    unsigned short hint[MAXO];
} Row;
typedef struct { int n, cap; Row *rows; unsigned ver; int stall; double vol; } Owner;
typedef struct { Owner o[MAXO]; unsigned seen[MAXO][MAXO]; } State;

#define MAXPC 3
static int NO; static int64_t LG;
static int npiece[MAXO], pnh[MAXO][MAXPC]; static HP phh[MAXO][MAXPC][8];   /* cell = union of convex pieces (CCW half-planes) */
static int nearo[MAXO][MAXO];
static long n_cut, n_kill, n_vfail, n_node, n_dead, n_open, n_split;
static double MINFRAC = 0.02, WMIN = 1e-5, WBASE = 0.012, VOLRATIO = 0.9;
static int STALLMAX = 2, MAXDEPTH = 40, VERB = 1; static long MAXROWS = 400000;
static int aborted = 0; static int BRMODE = 0; static double EXTMIN = 1e-6;

/* ---------- certificate trace (proof/CERTIFICATE.md): tag byte + LEB128 varints, signed values zigzag ---------- */
enum { T_PUSH = 1, T_WCAP, T_WEMPTY, T_CUT, T_KILL, T_HALVE, T_BRPOS, T_BCAP, T_BEMPTY, T_CLIPEND, T_BRROWS, T_DEAD, T_OPEN, T_ABORT, T_END };
static FILE *tr_fp = NULL; static long long tr_nrec = 0; static int tr_nd = 0, tr_drop[4 * MAXV];
static void tr_u(uint64_t v) { do { int c = (int)(v & 127); v >>= 7; putc_unlocked(c | (v ? 128 : 0), tr_fp); } while (v); }
static void tr_s(int64_t v) { tr_u(((uint64_t)v << 1) ^ (uint64_t)(v >> 63)); }
static void tr_rec(int tag) { putc_unlocked(tag, tr_fp); tr_nrec++; }
static void tr_drops(void) { tr_u((uint64_t)tr_nd); for (int i = 0; i < tr_nd; i++) tr_u((uint64_t)tr_drop[i]); }

/* ---------- exact helpers ---------- */
static inline i128 cdiv(i128 a, i128 b) { i128 q = a / b; if (a % b != 0 && a > 0) q++; return q; }
static inline i128 fdiv(i128 a, i128 b) { i128 q = a / b; if (a % b != 0 && a < 0) q--; return q; }
static u128 isqrt128(u128 n) { if (n == 0) return 0; u128 x = (u128)sqrt((double)n); while (x * x > n) x--; while ((x + 1) * (x + 1) <= n) x++; return x; }
static inline void dirk(int32_t k, int64_t *x, int64_t *y) { if (k <= MDIR) { *x = MDIR; *y = k; } else { *x = 2 * (int64_t)MDIR - k; *y = MDIR; } }
static inline double angk(int32_t k) { int64_t x, y; dirk(k, &x, &y); return atan2((double)y, (double)x); }
/* upper bound (rounded up) of max n.c over {h1,h2}; needs n in cone(n1,n2), cross(n1,n2)>0 */
static inline int pair_bound(const HP *h1, const HP *h2, int64_t nx, int64_t ny, int64_t *out) {
    int64_t d = (int64_t)h1->a * h2->b - (int64_t)h1->b * h2->a; if (d <= 0) return 0;
    i128 c1 = (i128)nx * h2->b - (i128)ny * h2->a, c2 = (i128)h1->a * ny - (i128)h1->b * nx;
    if (c1 < 0 || c2 < 0) return 0;
    i128 r = cdiv(c1 * h1->q + c2 * h2->q, d);
    if (r > ((i128)1 << 61) || r < -((i128)1 << 61)) return 0;      /* keep every bound safely inside int64 */
    *out = (int64_t)r; return 1;
}
static int sup_exact(const HP *h, const V2 *v, int n, int64_t nx, int64_t ny, int64_t *out) {
    double fx = (double)nx, fy = (double)ny, bm = -1e300; int bi = 0;
    for (int i = 0; i < n; i++) { double d = fx * v[i].x + fy * v[i].y; if (d > bm) { bm = d; bi = i; } }
    static const int off[5] = { 0, 1, -1, 2, -2 };
    for (int t = 0; t < 5 && t < n; t++) { int i = ((bi + off[t]) % n + n) % n, ip = (i + n - 1) % n; if (pair_bound(&h[ip], &h[i], nx, ny, out)) return 1; }
    return 0;
}
/* ---------- float helpers ---------- */
static double parea(const V2 *v, int n) { double s = 0; for (int i = 0; i < n; i++) { int j = (i + 1) % n; s += v[i].x * v[j].y - v[j].x * v[i].y; } return 0.5 * s; }
static inline V2 isect(const HP *p, const HP *q) {   /* float intersection of two boundary lines (real units) */
    double d = (double)p->a * q->b - (double)p->b * q->a; V2 r;
    double pq = (double)p->q / FIX, qq = (double)q->q / FIX;
    r.x = (pq * q->b - qq * p->b) / d; r.y = (p->a * qq - q->a * pq) / d; return r;
}
static void row_cache(Row *R) {
    const int64_t nx[4] = { R->ux, -R->uy, -R->ux, R->uy }, ny[4] = { R->uy, R->ux, -R->uy, -R->ux };
    double nu = sqrt((double)R->uu);
    for (int m = 0; m < 4; m++) {
        if (!sup_exact(R->h, R->v, R->n, nx[m], ny[m], &R->xs[m])) R->xs[m] = INT64_MAX / 4;
        double s = -1e300; for (int i = 0; i < R->n; i++) { double d = (nx[m] * R->v[i].x + ny[m] * R->v[i].y) / nu; if (d > s) s = d; }
        R->sup[m] = s;
    }
}
/* drop zero-length edges, cap the number of edges (dropping a half-plane only enlarges the polygon) */
static void row_simplify(Row *R) {
    for (int pass = 0; pass < 2 * MAXV; pass++) {
        int n = R->n; if (n <= 3) return; int best = -1; double bl = 1e300;
        for (int i = 0; i < n; i++) { V2 p = R->v[i], q = R->v[(i + 1) % n]; double l = fabs(p.x - q.x) + fabs(p.y - q.y); if (l < bl) { bl = l; best = i; } }
        if (!(bl < 1e-13 || n > MAXE)) return;
        int ip = (best + n - 1) % n, in = (best + 1) % n;
        double d = (double)R->h[ip].a * R->h[in].b - (double)R->h[ip].b * R->h[in].a;
        if (d <= 1e-3 * hypot(R->h[ip].a, R->h[ip].b) * hypot(R->h[in].a, R->h[in].b)) { if (bl < 1e-13) { /* nearly parallel neighbours: keep */ } return; }
        V2 m = isect(&R->h[ip], &R->h[in]);
        /* remove edge 'best': vertices best and best+1 merge into m */
        HP nh[MAXV]; V2 nv[MAXV]; int k = 0;
        if (tr_fp) tr_drop[tr_nd++] = best;
        for (int i = 0; i < n; i++) { if (i == best) continue; nh[k] = R->h[i]; nv[k] = (i == in) ? m : R->v[i]; k++; }
        memcpy(R->h, nh, k * sizeof(HP)); memcpy(R->v, nv, k * sizeof(V2)); R->n = k;
    }
}
/* replace vertices s..e (cyclic run, CCW) by the chord of half-plane c; p1 on edge s-1, p2 on edge e */
static void row_apply_cap(Row *R, int s, int e, HP c, V2 p1, V2 p2) {
    int n = R->n, len = ((e - s + n) % n) + 1; HP nh[MAXV]; V2 nv[MAXV]; int k = 0;
    if (n - len + 2 > MAXV) { fprintf(stderr, "internal error: polygon capacity exceeded\n"); exit(4); }
    tr_nd = 0;
    for (int t = 0; t < n - len; t++) { int i = (e + 1 + t) % n; nv[k] = R->v[i]; nh[k] = R->h[i]; k++; }   /* last one: i = s-1, edge h[s-1] */
    nv[k] = p1; nh[k] = c; k++; nv[k] = p2; nh[k] = R->h[e]; k++;
    memcpy(R->h, nh, k * sizeof(HP)); memcpy(R->v, nv, k * sizeof(V2)); R->n = k;
    row_simplify(R); row_cache(R);
}
/* add a VALID half-plane (e.g. a wall). returns 1 if the row is proved empty. */
/* tt = T_WCAP (arg = wall index) or T_BCAP (arg = row index) selects the trace record; tt + 1 = the 'empty' record */
static int row_clip(Row *R, HP c, int tt, long targ) {
    int n = R->n; double d[MAXV]; int nrem = 0; double cq = (double)c.q / FIX;
    for (int i = 0; i < n; i++) { d[i] = c.a * R->v[i].x + c.b * R->v[i].y - cq; if (d[i] > 0) nrem++; }
    if (nrem == 0) return 0;
    if (nrem == n) { int64_t b; if (sup_exact(R->h, R->v, n, -c.a, -c.b, &b) && b < -c.q) { if (tr_fp) { tr_rec(tt + 1); tr_u((uint64_t)targ); } return 1; } return 0; }
    if (n >= MAXV) return 0;                 /* no room for another edge: keep the (larger) polygon */
    int s = -1; for (int i = 0; i < n; i++) if (d[i] > 0 && !(d[(i + n - 1) % n] > 0)) { s = i; break; }
    int e = s; while (d[(e + 1) % n] > 0) e = (e + 1) % n;
    int sp = (s + n - 1) % n, en = (e + 1) % n;
    double t1 = d[sp] / (d[sp] - d[s]), t2 = d[en] / (d[en] - d[e]);
    V2 p1 = { R->v[sp].x + t1 * (R->v[s].x - R->v[sp].x), R->v[sp].y + t1 * (R->v[s].y - R->v[sp].y) };
    V2 p2 = { R->v[en].x + t2 * (R->v[e].x - R->v[en].x), R->v[en].y + t2 * (R->v[e].y - R->v[en].y) };
    row_apply_cap(R, s, e, c, p1, p2);
    if (tr_fp) { tr_rec(tt); tr_u((uint64_t)targ); tr_u((uint64_t)s); tr_u((uint64_t)e); tr_drops(); }
    return 0;
}
static void row_setang(Row *R, int32_t ka, int32_t kb) {
    R->ka = ka; R->kb = kb; int32_t km = ka + (kb - ka) / 2; dirk(km, &R->ux, &R->uy); R->uu = R->ux * R->ux + R->uy * R->uy;
    i128 rb = -1, wb = -1;
    for (int t = 0; t < 2; t++) {
        int64_t ex, ey; dirk(t ? kb : ka, &ex, &ey); int64_t ee = ex * ex + ey * ey;
        u128 s = isqrt128((u128)ee << 32);                          /* floor(|e| * 2^16) */
        int64_t dot = R->ux * ex + R->uy * ey, crs = R->ux * ey - R->uy * ex; if (crs < 0) crs = -crs;
        i128 rc = (((i128)R->uu * (i128)s) << (G - 17)) / (dot + crs);   /* floor(2^G uu |e|_low / (2 (dot+crs))) */
        i128 wc = (((i128)(ex + ey)) << (G + 15)) / (i128)(s + 1);        /* floor(2^G (ex+ey) / (2 |e|_up)) */
        if (rb < 0 || rc < rb) rb = rc; if (wb < 0 || wc < wb) wb = wc;
    }
    R->R = (int64_t)rb; R->W = (int64_t)wb;
    double nu = sqrt((double)R->uu); R->fux = R->ux / nu; R->fuy = R->uy / nu; R->fr = (double)R->R / (FIX * nu);
}
/* wall half-planes for the row's current W. returns 1 if proved empty */
static int row_wall(Row *R) {
    HP w[4] = { { 0, -1, -R->W }, { 1, 0, LG - R->W }, { 0, 1, LG - R->W }, { -1, 0, -R->W } };
    for (int m = 0; m < 4; m++) if (row_clip(R, w[m], T_WCAP, m)) return 1;
    return 0;
}
static int row_init(Row *R, int owner, int piece, int32_t ka, int32_t kb) {
    memset(R, 0, sizeof *R); row_setang(R, ka, kb);
    int n = pnh[owner][piece]; R->n = n;
    for (int i = 0; i < n; i++) R->h[i] = phh[owner][piece][i];
    for (int i = 0; i < n; i++) R->v[i] = isect(&R->h[(i + n - 1) % n], &R->h[i]);
    if (!(parea(R->v, n) > 0)) { fprintf(stderr, "bad cell polygon\n"); exit(2); }
    row_cache(R);
    if (row_wall(R)) return 0;
    row_cache(R); return 1;
}

/* ---------- kernel: float proposal ---------- */
typedef struct { int n, nin; double tprev[MAXV], tnext[MAXV]; unsigned char in[MAXV]; } KS;
static inline void ks_init(KS *k, int n) { k->n = n; k->nin = n; for (int i = 0; i < n; i++) { k->in[i] = 1; k->tprev[i] = 1; k->tnext[i] = 1; } }
static inline void ks_half(KS *k, const V2 *v, double nx, double ny, double t) {   /* open half-plane n.c > t */
    double d[MAXV]; int n = k->n;
    for (int i = 0; i < n; i++) d[i] = nx * v[i].x + ny * v[i].y - t;
    for (int i = 0; i < n; i++) {
        if (!k->in[i]) continue;
        if (d[i] <= 2e-12) { k->in[i] = 0; k->nin--; continue; }
        double dp = d[i == 0 ? n - 1 : i - 1], dn = d[i == n - 1 ? 0 : i + 1];
        if (dp < d[i]) { double s = d[i] / (d[i] - dp); if (s < k->tprev[i]) k->tprev[i] = s; }
        if (dn < d[i]) { double s = d[i] / (d[i] - dn); if (s < k->tnext[i]) k->tnext[i] = s; }
    }
}
/* ---------- kernel: exact verification that Q (edges Qh, float vertices Qv) lies in K(A; owner j) ---------- */
static int verify(const Row *A, const HP *Qh, const V2 *Qv, int m, const Owner *oj) {
    const int64_t ax[4] = { A->ux, -A->uy, -A->ux, A->uy }, ay[4] = { A->uy, A->ux, -A->uy, -A->ux };
    int64_t SA[4];
    for (int t = 0; t < 4; t++) { int64_t hq; if (!sup_exact(Qh, Qv, m, -ax[t], -ay[t], &hq)) return 0; SA[t] = A->R - hq; }
    for (int bi = 0; bi < oj->n; bi++) {
        const Row *B = &oj->rows[bi];
        int64_t dot = A->ux * B->ux + A->uy * B->uy, crs = A->ux * B->uy - A->uy * B->ux; if (dot < 0) dot = -dot; if (crs < 0) crs = -crs;
        i128 D = (i128)dot + crs;
        int64_t sB = (int64_t)fdiv((i128)B->R * D, B->uu);      /* support of core B along a normal of A (floor) */
        int64_t sA = (int64_t)fdiv((i128)A->R * D, A->uu);      /* support of core A along a normal of B (floor) */
        const int64_t bx[4] = { B->ux, -B->uy, -B->ux, B->uy }, by[4] = { B->uy, B->ux, -B->uy, -B->ux };
        for (int t = 0; t < 4; t++) {
            int64_t hb; if (!sup_exact(B->h, B->v, B->n, ax[t], ay[t], &hb)) return 0;
            if (!(hb - sB < SA[t])) return 0;
            int64_t hq; if (!sup_exact(Qh, Qv, m, -bx[t], -by[t], &hq)) return 0;
            if (!(B->xs[t] + hq < B->R + sA)) return 0;
        }
    }
    return 1;
}
/* returns 0 nothing, 1 cut applied, 2 row A is dead (verified) */
static int cut_pair(Row *A, const Owner *oj, int j, int ti, int tk) {
    int n = A->n; KS k; ks_init(&k, n);
    double ax = A->fux, ay = A->fuy, ra = A->fr;
    const double nAx[4] = { ax, -ay, -ax, ay }, nAy[4] = { ay, ax, -ay, -ax };
    double tA[4] = { -1e300, -1e300, -1e300, -1e300 };
    int nb = oj->n, h = A->hint[j]; if (h >= nb) h = 0;
    for (int q = 0; q < nb; q++) {
        int bi = (q == 0) ? h : (q <= h ? q - 1 : q); const Row *B = &oj->rows[bi];
        double bx = B->fux, by = B->fuy, rb = B->fr, s = fabs(ax * bx + ay * by) + fabs(ax * by - ay * bx);
        const double nBx[4] = { bx, -by, -bx, by }, nBy[4] = { by, bx, -by, -bx };
        for (int m = 0; m < 4; m++) { ks_half(&k, A->v, nBx[m], nBy[m], B->sup[m] - rb - ra * s); if (k.nin == 0) { A->hint[j] = (unsigned short)bi; return 0; } }
        for (int m = 0; m < 4; m++) {
            double sp = -1e300; for (int i = 0; i < B->n; i++) { double d = nAx[m] * B->v[i].x + nAy[m] * B->v[i].y; if (d > sp) sp = d; }
            double t = sp - rb * s - ra;
            if (t > tA[m]) { tA[m] = t; ks_half(&k, A->v, nAx[m], nAy[m], t); if (k.nin == 0) { A->hint[j] = (unsigned short)bi; return 0; } }
        }
    }
    if (k.nin == n) { if (verify(A, A->h, A->v, n, oj)) return 2; n_vfail++; return 0; }
    if (n >= MAXV) return 0;                 /* no room for another edge */
    /* best run of inside vertices */
    double a0 = parea(A->v, n); int bs = -1, be = -1; double barea = 0; V2 bp1 = { 0, 0 }, bp2 = { 0, 0 };
    const double SAFE = 1.0 - 1e-7;
    for (int s = 0; s < n; s++) {
        if (!k.in[s] || k.in[(s + n - 1) % n]) continue;
        int e = s; while (k.in[(e + 1) % n]) e = (e + 1) % n;
        int sp = (s + n - 1) % n, en = (e + 1) % n; double t1 = k.tprev[s] * SAFE, t2 = k.tnext[e] * SAFE;
        V2 p1 = { A->v[s].x + t1 * (A->v[sp].x - A->v[s].x), A->v[s].y + t1 * (A->v[sp].y - A->v[s].y) };
        V2 p2 = { A->v[e].x + t2 * (A->v[en].x - A->v[e].x), A->v[e].y + t2 * (A->v[en].y - A->v[e].y) };
        V2 cap[MAXV + 2]; int m = 0; cap[m++] = p1; for (int i = s; ; i = (i + 1) % n) { cap[m++] = A->v[i]; if (i == e) break; } cap[m++] = p2;
        double ar = parea(cap, m); if (ar > barea) { barea = ar; bs = s; be = e; bp1 = p1; bp2 = p2; }
    }
    if (bs < 0 || barea < MINFRAC * a0) return 0;
    /* integer half-plane: outward normal of chord p1->p2 is (dy,-dx); keep a.c <= q */
    double dx = bp2.x - bp1.x, dy = bp2.y - bp1.y, nx = dy, ny = -dx, mx = fmax(fabs(nx), fabs(ny)); if (mx < 1e-14) return 0;
    HP c; c.a = (int32_t)llround(nx / mx * NSCALE); c.b = (int32_t)llround(ny / mx * NSCALE);
    double q1 = (c.a * bp1.x + c.b * bp1.y) * FIX, q2 = (c.a * bp2.x + c.b * bp2.y) * FIX; c.q = (int64_t)ceil(fmax(q1, q2)) + 64;
    /* cap Q = P ^ {a.c >= q}: edges h[s-1], h[s..e], reversed cut */
    int sp = (bs + n - 1) % n, en = (be + 1) % n; double cq = (double)c.q / FIX;
    double ds = c.a * A->v[bs].x + c.b * A->v[bs].y - cq, dsp = c.a * A->v[sp].x + c.b * A->v[sp].y - cq;
    double de = c.a * A->v[be].x + c.b * A->v[be].y - cq, den = c.a * A->v[en].x + c.b * A->v[en].y - cq;
    if (!(ds > 0 && de > 0 && dsp < 0 && den < 0)) return 0;
    double t1 = dsp / (dsp - ds), t2 = den / (den - de);
    V2 p1 = { A->v[sp].x + t1 * (A->v[bs].x - A->v[sp].x), A->v[sp].y + t1 * (A->v[bs].y - A->v[sp].y) };
    V2 p2 = { A->v[en].x + t2 * (A->v[be].x - A->v[en].x), A->v[en].y + t2 * (A->v[be].y - A->v[en].y) };
    HP Qh[MAXV + 2]; V2 Qv[MAXV + 2]; int m = 0;
    Qv[m] = p1; Qh[m] = A->h[sp]; m++;
    for (int i = bs; ; i = (i + 1) % n) { Qv[m] = A->v[i]; Qh[m] = A->h[i]; m++; if (i == be) break; }
    Qv[m] = p2; Qh[m] = (HP){ -c.a, -c.b, -c.q }; m++;
    if (!verify(A, Qh, Qv, m, oj)) { n_vfail++; return 0; }
    row_apply_cap(A, bs, be, c, p1, p2);
    if (tr_fp) { tr_rec(T_CUT); tr_u(ti); tr_u(tk); tr_u(j); tr_u(bs); tr_u(be); tr_s(c.a); tr_s(c.b); tr_s(c.q); tr_drops(); }
    return 1;
}

/* ---------- propagation / refinement / search ---------- */
static long totrows(const State *S) { long t = 0; for (int i = 0; i < NO; i++) t += S->o[i].n; return t; }
static int propagate(State *S) {
    for (;;) {
        int any = 0;
        for (int i = 0; i < NO; i++) {
            Owner *o = &S->o[i];
            for (int j = 0; j < NO; j++) {
                if (!nearo[i][j] || S->seen[i][j] == S->o[j].ver) continue;
                unsigned vj = S->o[j].ver; int changed = 0;
                for (int k = 0; k < o->n; k++) {
                    int guard = 0, r;
                    while ((r = cut_pair(&o->rows[k], &S->o[j], j, i, k)) == 1) { n_cut++; changed = 1; if (++guard > 60) break; }
                    if (r == 2 && tr_fp) { tr_rec(T_KILL); tr_u(i); tr_u(k); tr_u(j); }
                    if (r == 2) { o->rows[k] = o->rows[--o->n]; n_kill++; changed = 1; k--; if (o->n == 0) return -1; }
                }
                S->seen[i][j] = vj;
                if (changed) { o->ver++; any = 1; }
            }
        }
        if (!any) return 0;
    }
}
static void owner_push(Owner *o, const Row *R) { if (o->n == o->cap) { o->cap = o->cap ? o->cap * 2 : 16; o->rows = realloc(o->rows, o->cap * sizeof(Row)); } o->rows[o->n++] = *R; }
static double rwidth(const Row *R) { return angk(R->kb) - angk(R->ka); }
static double owner_width(const Owner *o) { double w = 0; for (int k = 0; k < o->n; k++) { double d = rwidth(&o->rows[k]); if (d > w) w = d; } return w; }
static double owner_vol(const Owner *o) { double v = 0; for (int k = 0; k < o->n; k++) v += parea(o->rows[k].v, o->rows[k].n) * rwidth(&o->rows[k]); return v; }
/* split rows of owner i wider than width; returns -1 if owner became empty */
static int split_owner(State *S, int i, double width) {
    Owner *o = &S->o[i]; int n0 = o->n, ch = 0; Owner t = *o; t.n = 0; t.cap = 0; t.rows = NULL;
    for (int k = 0; k < n0; k++) {
        Row *A = &o->rows[k];
        if (rwidth(A) <= width * 1.0000001 || A->kb - A->ka < 2) { owner_push(&t, A); continue; }
        int32_t km = A->ka + (A->kb - A->ka) / 2; ch = 1; n_split++;
        if (tr_fp) { tr_rec(T_HALVE); tr_u(i); tr_u(t.n); }
        for (int side = 0; side < 2; side++) { Row B = *A; row_setang(&B, side ? km : A->ka, side ? A->kb : km); if (!row_wall(&B)) { row_cache(&B); owner_push(&t, &B); if (tr_fp) tr_rec(T_PUSH); } }
    }
    free(o->rows); o->rows = t.rows; o->n = t.n; o->cap = t.cap; if (ch) o->ver++;
    return o->n == 0 ? -1 : 0;
}
static double WSTART = 0;
static int settle(State *S, int verb, double wmin) {
    for (int i = 0; i < NO; i++) { S->o[i].stall = 0; S->o[i].vol = owner_vol(&S->o[i]); }
    for (int round = 0; ; round++) {
        if (propagate(S) < 0) return -1;
        double wmax = 0, wlo = 1e9; int nsplit = 0;
        for (int i = 0; i < NO; i++) { Owner *o = &S->o[i]; double w = owner_width(o), v = owner_vol(o); if (w > wmax) wmax = w; if (w < wlo) wlo = w; if (v < VOLRATIO * o->vol) o->stall = 0; else o->stall++; o->vol = v; }
        if (verb >= 2) { printf("   r%-2d width[%.5f,%.5f]deg rows=%ld cuts=%ld kills=%ld vfail=%ld | rows:", round, wlo * 180 / M_PI, wmax * 180 / M_PI, totrows(S), n_cut, n_kill, n_vfail); for (int i = 0; i < NO; i++) printf(" %d", S->o[i].n); printf("\n"); fflush(stdout); }
        if (totrows(S) > MAXROWS) { aborted = 1; if (tr_fp) tr_rec(T_ABORT); return 0; }
        for (int i = 0; i < NO; i++) {
            Owner *o = &S->o[i]; double w = owner_width(o);
            if (w <= wmin * 1.0000001) continue;
            if (w > WBASE * 1.0000001 || o->stall < STALLMAX) { if (split_owner(S, i, w * 0.5) < 0) return -1; nsplit++; }
        }
        if (!nsplit) return 0;
    }
}
/* ---------- debugging aid: a known feasible packing ("witness") must survive every step ---------- */
static int HAVEW = 0; static double wx[MAXO], wy[MAXO], wth[MAXO]; static long n_wchk = 0;
static int wit_in_row(const Row *R, int i) {
    double a = fmod(wth[i], M_PI / 2); if (a < 0) a += M_PI / 2; double a0 = angk(R->ka) - 1e-9, a1 = angk(R->kb) + 1e-9;
    if (!((a >= a0 && a <= a1) || (a + M_PI / 2 >= a0 && a + M_PI / 2 <= a1) || (a - M_PI / 2 >= a0 && a - M_PI / 2 <= a1))) return 0;
    for (int k = 0; k < R->n; k++) { double d = R->h[k].a * wx[i] + R->h[k].b * wy[i] - (double)R->h[k].q / FIX; if (d > 1e-7 * hypot(R->h[k].a, R->h[k].b)) return 0; }
    return 1;
}
static int wit_ok(const State *S) {
    if (!HAVEW) return 0; n_wchk++;
    for (int i = 0; i < NO; i++) { int ok = 0; for (int k = 0; k < S->o[i].n && !ok; k++) ok = wit_in_row(&S->o[i].rows[k], i); if (!ok) return 0; }
    return 1;
}
static int row_bbox(const Row *R, int64_t b[4]) {   /* exact: xmin xmax ymin ymax (fixed units), outward */
    int64_t t;
    if (!sup_exact(R->h, R->v, R->n, -1, 0, &t)) return 0; b[0] = -t;
    if (!sup_exact(R->h, R->v, R->n, 1, 0, &t)) return 0; b[1] = t;
    if (!sup_exact(R->h, R->v, R->n, 0, -1, &t)) return 0; b[2] = -t;
    if (!sup_exact(R->h, R->v, R->n, 0, 1, &t)) return 0; b[3] = t; return 1;
}
static void owner_box(const Owner *o, int64_t b[4], int32_t *k0, int32_t *k1, int32_t *g0, int32_t *g1) {
    b[0] = b[2] = INT64_MAX; b[1] = b[3] = INT64_MIN; *k0 = INT32_MAX; *k1 = INT32_MIN;
    /* angle window reported as [k0,k1] and the largest gap (g0,g1) inside it, to show wrap-around windows */
    for (int k = 0; k < o->n; k++) { int64_t r[4]; const Row *R = &o->rows[k];
        if (!row_bbox(R, r)) { r[0] = r[2] = 0; r[1] = r[3] = LG; }
        if (r[0] < b[0]) b[0] = r[0]; if (r[1] > b[1]) b[1] = r[1]; if (r[2] < b[2]) b[2] = r[2]; if (r[3] > b[3]) b[3] = r[3];
        if (R->ka < *k0) *k0 = R->ka; if (R->kb > *k1) *k1 = R->kb; }
    /* largest gap: sort row intervals */
    int n = o->n; int32_t *a = malloc(2 * n * sizeof(int32_t)); for (int k = 0; k < n; k++) { a[2 * k] = o->rows[k].ka; a[2 * k + 1] = o->rows[k].kb; }
    for (int x = 1; x < n; x++) { int32_t p = a[2 * x], q = a[2 * x + 1]; int y = x - 1; while (y >= 0 && a[2 * y] > p) { a[2 * y + 2] = a[2 * y]; a[2 * y + 3] = a[2 * y + 1]; y--; } a[2 * y + 2] = p; a[2 * y + 3] = q; }
    *g0 = *g1 = -1; int32_t cur = n ? a[1] : 0, best = 0;
    for (int x = 1; x < n; x++) { if (a[2 * x] - cur > best) { best = a[2 * x] - cur; *g0 = cur; *g1 = a[2 * x]; } if (a[2 * x + 1] > cur) cur = a[2 * x + 1]; }
    free(a);
}
static void detail(const State *S, const char *tag) {
    for (int i = 0; i < NO; i++) { int64_t b[4]; int32_t k0, k1, g0, g1; owner_box(&S->o[i], b, &k0, &k1, &g0, &g1);
        printf("%s owner %2d rows=%5d X[%.9f,%.9f] Y[%.9f,%.9f] k[%d,%d] gap(%d,%d) ang[%.5f,%.5f]", tag, i, S->o[i].n, b[0] / FIX, b[1] / FIX, b[2] / FIX, b[3] / FIX, k0, k1, g0, g1, angk(k0) * 180 / M_PI, angk(k1) * 180 / M_PI);
        if (g0 >= 0) printf(" gapdeg(%.5f,%.5f)", angk(g0) * 180 / M_PI, angk(g1) * 180 / M_PI); printf("\n"); }
}
/* exact leaf dump: per owner an outward octagon (integer bounds of x, y, x+y, x-y) and the angle k-window */
static FILE *leaf_fp = NULL; static long leaf_id = 0;
static void leaf_dump(const State *S) {
    if (!leaf_fp) return;
    fprintf(leaf_fp, "LEAF %ld %lld %d\n", ++leaf_id, (long long)LG, NO);
    for (int i = 0; i < NO; i++) { const Owner *o = &S->o[i]; int64_t b[4]; int32_t k0, k1, g0, g1; owner_box(o, b, &k0, &k1, &g0, &g1);
        static const int dx[4] = { 1, -1, 1, -1 }, dy[4] = { 1, -1, -1, 1 }; int64_t d[4] = { INT64_MIN, INT64_MIN, INT64_MIN, INT64_MIN };
        for (int k = 0; k < o->n; k++) for (int t = 0; t < 4; t++) { int64_t v; if (!sup_exact(o->rows[k].h, o->rows[k].v, o->rows[k].n, dx[t], dy[t], &v)) v = 4 * LG; if (v > d[t]) d[t] = v; }
        fprintf(leaf_fp, "O %d %d %lld %lld %lld %lld %lld %lld %lld %lld %d %d %d %d\n", i, o->n, (long long)b[0], (long long)b[1], (long long)b[2], (long long)b[3],
                (long long)-d[1], (long long)d[0], (long long)-d[3], (long long)d[2], k0, k1, g0, g1); }
    fflush(leaf_fp);
}
static void state_copy(State *D, const State *S) {
    memcpy(D->seen, S->seen, sizeof S->seen);
    for (int i = 0; i < NO; i++) { D->o[i] = S->o[i]; D->o[i].cap = S->o[i].n ? S->o[i].n : 1; D->o[i].rows = malloc(D->o[i].cap * sizeof(Row)); memcpy(D->o[i].rows, S->o[i].rows, S->o[i].n * sizeof(Row)); }
}
static void state_free(State *S) { for (int i = 0; i < NO; i++) free(S->o[i].rows); }
static int cmp_row_k(const void *a, const void *b) { const Row *x = a, *y = b; return x->ka < y->ka ? -1 : x->ka > y->ka; }
/* branching score: spread of an owner's rows relative to a single row (angle/position correlation) */
static int choose_branch(const State *S) {
    int bi = -1; double bs = 0;
    for (int i = 0; i < NO; i++) {
        const Owner *o = &S->o[i]; if (o->n < 4) continue;
        double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9, asum = 0;
        for (int k = 0; k < o->n; k++) { const Row *R = &o->rows[k]; asum += parea(R->v, R->n); for (int v = 0; v < R->n; v++) { if (R->v[v].x < x0) x0 = R->v[v].x; if (R->v[v].x > x1) x1 = R->v[v].x; if (R->v[v].y < y0) y0 = R->v[v].y; if (R->v[v].y > y1) y1 = R->v[v].y; } }
        double sc = (x1 - x0) * (y1 - y0) / (asum / o->n + 1e-300);
        if (sc > bs) { bs = sc; bi = i; }
    }
    return bi;
}
static int solve(State *S, int depth) {
    n_node++;
    double wm = WMIN; if (WSTART > 0) { wm = WSTART / (double)(1 << (depth > 20 ? 20 : depth)); if (wm < WMIN) wm = WMIN; }
    int wit = wit_ok(S);
    int sr = settle(S, depth == 0 ? VERB : 0, wm);
    if (wit && (sr < 0 || !wit_ok(S))) { printf("WITNESS LOST at depth %d (settle=%d)\n", depth, sr); fflush(stdout); exit(3); }
    if (wit && VERB >= 1) { printf("%*switness alive d=%d\n", depth, "", depth); }
    if (sr < 0) { n_dead++; if (tr_fp) tr_rec(T_DEAD); return 0; }
    if (BRMODE == 1 && !aborted && depth < MAXDEPTH) {
        double best = 0, bmid = 0; int bo = -1, bd = 0;
        for (int i = 0; i < NO; i++) { double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9; const Owner *o = &S->o[i];
            for (int k = 0; k < o->n; k++) for (int v = 0; v < o->rows[k].n; v++) { V2 p = o->rows[k].v[v]; if (p.x < x0) x0 = p.x; if (p.x > x1) x1 = p.x; if (p.y < y0) y0 = p.y; if (p.y > y1) y1 = p.y; }
            if (x1 - x0 > best) { best = x1 - x0; bo = i; bd = 0; bmid = 0.5 * (x0 + x1); } if (y1 - y0 > best) { best = y1 - y0; bo = i; bd = 1; bmid = 0.5 * (y0 + y1); } }
        if (VERB >= 1 && depth <= 4) { printf("%*spnode d=%d rows=%ld ext=%.5f owner %d dim %d (nodes=%ld dead=%ld open=%ld)\n", depth, "", depth, totrows(S), best, bo, bd, n_node, n_dead, n_open); fflush(stdout); }
        if (best < EXTMIN) { n_open++; if (tr_fp) tr_rec(T_OPEN); leaf_dump(S); if (VERB >= 2 || n_open <= 3) detail(S, "OPEN"); return 1; }
        int64_t X = llround(bmid * FIX); int open = 0;
        if (tr_fp) { tr_rec(T_BRPOS); tr_u(bo); tr_u(bd); tr_s(X); }
        for (int side = 0; side < 2 && !aborted; side++) {
            State C; state_copy(&C, S); Owner *c = &C.o[bo]; int m = 0;
            HP hp = bd == 0 ? (side ? (HP){ -1, 0, -X } : (HP){ 1, 0, X }) : (side ? (HP){ 0, -1, -X } : (HP){ 0, 1, X });
            for (int k = 0; k < c->n; k++) { Row R = c->rows[k]; if (!row_clip(&R, hp, T_BCAP, k)) { row_cache(&R); c->rows[m++] = R; } }
            c->n = m; c->ver++;
            if (tr_fp) tr_rec(T_CLIPEND);
            if (m == 0) { n_node++; n_dead++; if (tr_fp) tr_rec(T_DEAD); } else open += solve(&C, depth + 1);
            state_free(&C);
        }
        return open;
    }
    int bi = (aborted || depth >= MAXDEPTH) ? -1 : choose_branch(S);
    if (VERB >= 1 && depth <= 6) { printf("%*snode d=%d rows=%ld branch owner %d (nodes=%ld dead=%ld open=%ld cuts=%ld)\n", depth, "", depth, totrows(S), bi, n_node, n_dead, n_open, n_cut); fflush(stdout); }
    if (bi < 0) { n_open++; if (tr_fp) tr_rec(T_OPEN); leaf_dump(S); if (VERB >= 2 || n_open <= 3) { char tag[32]; snprintf(tag, sizeof tag, "OPEN%ld", n_open); detail(S, tag); } return 1; }
    Owner *o = &S->o[bi]; Row *old = NULL;
    if (tr_fp) { old = malloc(o->n * sizeof(Row)); memcpy(old, o->rows, o->n * sizeof(Row)); }
    qsort(o->rows, o->n, sizeof(Row), cmp_row_k);
    int half = o->n / 2, open = 0;
    if (tr_fp) {   /* the permutation applied by qsort: byte-identical rows are interchangeable */
        char *used = calloc(o->n, 1); tr_rec(T_BRROWS); tr_u(bi); tr_u(o->n); tr_u(half);
        for (int t = 0; t < o->n; t++) { int u = 0; while (used[u] || memcmp(&old[u], &o->rows[t], sizeof(Row))) u++; used[u] = 1; tr_u(u); }
        free(used); free(old);
    }
    for (int side = 0; side < 2 && !aborted; side++) {
        State C; state_copy(&C, S); Owner *c = &C.o[bi];
        if (side == 0) c->n = half; else { memmove(c->rows, c->rows + half, (c->n - half) * sizeof(Row)); c->n -= half; }
        c->ver++; open += solve(&C, depth + 1); state_free(&C);
    }
    return open;
}
int main(int argc, char **argv) {
    if (getenv("TRACE")) {   /* opened first: with TRACE=- the trace takes over stdout and all text goes to stderr */
        const char *tp = getenv("TRACE");
        if (!strcmp(tp, "-")) { fflush(stdout); int fd = dup(1); if (fd < 0 || dup2(2, 1) < 0) { perror("trace"); return 2; } tr_fp = fdopen(fd, "wb"); }
        else tr_fp = fopen(tp, "wb");
        if (!tr_fp) { perror("trace"); return 2; } setvbuf(tr_fp, NULL, _IOFBF, 1 << 20);
    }
    if (argc < 2) { fprintf(stderr, "usage: sqx instance [wmin_deg] [wbase_deg] [maxdepth] [verb] [minfrac] [stallmax] [volratio] [maxrows]\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("open"); return 2; }
    if (argc > 2) WMIN = atof(argv[2]) * M_PI / 180; if (argc > 3) WBASE = atof(argv[3]) * M_PI / 180; if (argc > 4) MAXDEPTH = atoi(argv[4]);
    if (argc > 5) VERB = atoi(argv[5]); if (argc > 6) MINFRAC = atof(argv[6]); if (argc > 7) STALLMAX = atoi(argv[7]); if (argc > 8) VOLRATIO = atof(argv[8]); if (argc > 9) MAXROWS = atol(argv[9]);
    if (argc > 10) BRMODE = atoi(argv[10]); if (argc > 11) EXTMIN = atof(argv[11]); if (argc > 12) WSTART = atof(argv[12]) * M_PI / 180;
    long long lg; if (fscanf(f, "%lld %d", &lg, &NO) != 2 || NO < 1 || NO > MAXO || lg <= 0 || lg > ((long long)16 << G)) return 2; LG = lg;
    double ccx[MAXO], ccy[MAXO];
    for (int i = 0; i < NO; i++) {
        if (fscanf(f, "%d", &npiece[i]) != 1 || npiece[i] > MAXPC || npiece[i] < 1) return 2; ccx[i] = ccy[i] = 0; int cnt = 0;
        for (int p = 0; p < npiece[i]; p++) { if (fscanf(f, "%d", &pnh[i][p]) != 1 || pnh[i][p] > 8 || pnh[i][p] < 3) return 2;
            for (int k = 0; k < pnh[i][p]; k++) { long long a, b, q; if (fscanf(f, "%lld %lld %lld", &a, &b, &q) != 3) return 2;
                if (a < -NSCALE || a > NSCALE || b < -NSCALE || b > NSCALE) return 2; phh[i][p][k] = (HP){ (int32_t)a, (int32_t)b, q }; }
            for (int k = 0; k < pnh[i][p]; k++) { V2 v = isect(&phh[i][p][(k + pnh[i][p] - 1) % pnh[i][p]], &phh[i][p][k]); ccx[i] += v.x; ccy[i] += v.y; cnt++; } }
        ccx[i] /= cnt; ccy[i] /= cnt;
    }
    fclose(f);
    if (getenv("WITNESS")) { FILE *w = fopen(getenv("WITNESS"), "r"); if (!w) { perror("witness"); return 2; }
        for (int i = 0; i < NO; i++) if (fscanf(w, "%lf %lf %lf", &wx[i], &wy[i], &wth[i]) != 3) return 2; fclose(w); HAVEW = 1; }
    State S; memset(&S, 0, sizeof S); const int N0 = 8;
    int32_t rk0[MAXO], rk1[MAXO]; for (int i = 0; i < NO; i++) { rk0[i] = 0; rk1[i] = 2 * MDIR; }
    if (getenv("RESTRICT")) {   /* "owner:deg_lo:deg_hi,..."  (angle window, degrees in [0,90]) or "owner:k:klo:khi" in k units */
        char *sp = strdup(getenv("RESTRICT")), *tok = strtok(sp, ",");
        while (tok) { int o; double a, b; long ka, kb;
            if (sscanf(tok, "%d:k:%ld:%ld", &o, &ka, &kb) == 3) { if (o < 0 || o >= NO || ka < 0 || kb > 2 * MDIR || ka >= kb) { fprintf(stderr, "bad RESTRICT window\n"); return 2; } rk0[o] = (int32_t)ka; rk1[o] = (int32_t)kb; }
            else if (sscanf(tok, "%d:%lf:%lf", &o, &a, &b) == 3 && o >= 0 && o < NO && a >= 0 && b <= 90 && a < b) { double t;
                t = a * M_PI / 180; rk0[o] = (int32_t)llround(a <= 45 ? MDIR * tan(t) : 2.0 * MDIR - MDIR / tan(t));
                t = b * M_PI / 180; rk1[o] = (int32_t)llround(b <= 45 ? MDIR * tan(t) : 2.0 * MDIR - MDIR / tan(t)); }
            else { fprintf(stderr, "bad RESTRICT token\n"); return 2; }
            if (rk0[o] >= rk1[o]) { fprintf(stderr, "bad RESTRICT window\n"); return 2; }
            printf("restrict owner %d to k[%d,%d] = [%.5f,%.5f] deg\n", o, rk0[o], rk1[o], angk(rk0[o]) * 180 / M_PI, angk(rk1[o]) * 180 / M_PI);
            tok = strtok(NULL, ","); }
    }
    if (tr_fp) { fputs("SQXT", tr_fp); tr_u(1); tr_u(NO); tr_u((uint64_t)LG); for (int i = 0; i < NO; i++) { tr_u(rk0[i]); tr_u(rk1[i]); } }
    for (int i = 0; i < NO; i++) {
        for (int j = 0; j < NO; j++) { nearo[i][j] = (i != j) && hypot(ccx[i] - ccx[j], ccy[i] - ccy[j]) < 2.7; S.seen[i][j] = (unsigned)-1; }
        for (int p = 0; p < npiece[i]; p++) for (int k = 0; k < N0; k++) { Row R; int32_t a = rk0[i] + (int32_t)(((int64_t)(rk1[i] - rk0[i]) * k) / N0), b = rk0[i] + (int32_t)(((int64_t)(rk1[i] - rk0[i]) * (k + 1)) / N0);
            if (b > a && row_init(&R, i, p, a, b)) { owner_push(&S.o[i], &R); if (tr_fp) tr_rec(T_PUSH); } }
        if (S.o[i].n == 0) { printf("RESULT INFEASIBLE (owner %d empty at init)\n", i);
            if (tr_fp) { tr_rec(T_DEAD); long long nr = tr_nrec; tr_rec(T_END); tr_u((uint64_t)nr); tr_u(0); if (fclose(tr_fp)) { perror("trace"); return 2; } } return 0; }
    }
    if (getenv("LEAFDUMP")) { leaf_fp = fopen(getenv("LEAFDUMP"), "w"); if (!leaf_fp) { perror("leafdump"); return 2; } }
    if (HAVEW && !wit_ok(&S)) { printf("witness not inside the initial cells\n"); return 3; }
    int open = solve(&S, 0);
    if (HAVEW) printf("witness checks: %ld\n", n_wchk);
    if (tr_fp) { long long nr = tr_nrec; tr_rec(T_END); tr_u((uint64_t)nr); tr_u(aborted ? 2 : open ? 1 : 0); if (fclose(tr_fp)) { perror("trace"); return 2; } }
    printf("RESULT %s nodes=%ld dead=%ld open=%ld cuts=%ld kills=%ld splits=%ld vfail=%ld\n", aborted ? "ABORTED" : (open ? "OPEN" : "INFEASIBLE"), n_node, n_dead, n_open, n_cut, n_kill, n_split, n_vfail);
    return 0;
}
