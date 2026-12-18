/* sqprop.c -- FLOAT PROTOTYPE (not rigorous) of angle-row arc-consistency propagation
 * for unit squares in a square container.
 *
 * Each square ("owner") has a domain = list of rows; a row = angle interval x convex polygon
 * for the centre.  For a row A of owner i and another owner j we compute the open convex
 * "kernel" K = { c : the core of A at c overlaps the core of every row B of j at every centre
 * of B's polygon }.  No valid centre of i lies in K, so any chord cutting off vertices of the
 * polygon that lie in K is a valid cut.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXV 48
#define MAXO 32
typedef struct { double x, y; } V2;
typedef struct { int n; V2 v[MAXV]; } Poly;
typedef struct {
    double a, b;          /* angle interval, within [0, pi/2] */
    double ux, uy;        /* core direction (cos mid, sin mid) */
    double r;             /* core half-width */
    double hmin;          /* min wall half-extent over the interval */
    Poly P;
    double sup[4];        /* support of P in directions +u, +u_perp, -u, -u_perp */
    int hint[MAXO];
} Row;
typedef struct { int n, cap; Row *rows; double mx, my; int dirty; } Owner;

static int NO;                 /* number of owners */
static Owner own[MAXO];
static int nmarks_all; static double allmx[64], allmy[64]; static int assigned[64];
static double LO, HI, WCON;
static long n_cut = 0, n_kill = 0, n_pair = 0;

static double poly_area(const Poly *P) {
    double s = 0; for (int i = 0; i < P->n; i++) { int j = (i + 1) % P->n; s += P->v[i].x * P->v[j].y - P->v[j].x * P->v[i].y; }
    return 0.5 * s;
}
static double support(const Poly *P, double nx, double ny) {
    double m = -1e300; for (int i = 0; i < P->n; i++) { double d = nx * P->v[i].x + ny * P->v[i].y; if (d > m) m = d; }
    return m;
}
/* keep nx*x + ny*y >= t */
static void clip(Poly *P, double nx, double ny, double t) {
    Poly Q; Q.n = 0; int n = P->n;
    for (int i = 0; i < n; i++) {
        V2 p = P->v[i], q = P->v[(i + 1) % n];
        double dp = nx * p.x + ny * p.y - t, dq = nx * q.x + ny * q.y - t;
        if (dp >= 0) { if (Q.n < MAXV) Q.v[Q.n++] = p; }
        if ((dp > 0 && dq < 0) || (dp < 0 && dq > 0)) {
            double s = dp / (dp - dq); V2 m = { p.x + s * (q.x - p.x), p.y + s * (q.y - p.y) };
            if (Q.n < MAXV) Q.v[Q.n++] = m;
        }
    }
    *P = Q;
}
/* drop near-duplicate vertices; enlarge-by-edge-removal if too many vertices */
static void simplify(Poly *P) {
    Poly Q; Q.n = 0;
    for (int i = 0; i < P->n; i++) {
        V2 p = P->v[i], q = P->v[(i + 1) % P->n];
        if (fabs(p.x - q.x) + fabs(p.y - q.y) > 1e-13) Q.v[Q.n++] = p;
    }
    *P = Q;
    while (P->n > 20) {
        /* remove the shortest edge (i,i+1) by intersecting its neighbour edges */
        int n = P->n, best = -1; double bl = 1e300;
        for (int i = 0; i < n; i++) {
            V2 p = P->v[i], q = P->v[(i + 1) % n];
            double l = hypot(q.x - p.x, q.y - p.y); if (l < bl) { bl = l; best = i; }
        }
        int i0 = (best + n - 1) % n, i1 = best, i2 = (best + 1) % n, i3 = (best + 2) % n;
        V2 a = P->v[i0], b = P->v[i1], c = P->v[i2], d = P->v[i3];
        double d1x = b.x - a.x, d1y = b.y - a.y, d2x = c.x - d.x, d2y = c.y - d.y;
        double den = d1x * d2y - d1y * d2x;
        if (fabs(den) < 1e-14) break;
        double s = ((d.x - a.x) * d2y - (d.y - a.y) * d2x) / den;
        if (s < 1.0) break;   /* not converging */
        V2 m = { a.x + s * d1x, a.y + s * d1y };
        Poly R; R.n = 0;
        for (int k = 0; k < n; k++) { if (k == i1) R.v[R.n++] = m; else if (k != i2) R.v[R.n++] = P->v[k]; }
        *P = R;
    }
}
static void row_setang(Row *R, double a, double b) {
    R->a = a; R->b = b; double mid = 0.5 * (a + b), del = 0.5 * (b - a);
    R->ux = cos(mid); R->uy = sin(mid); R->r = 0.5 / (cos(del) + sin(del));
    double ha = 0.5 * (cos(a) + sin(a)), hb = 0.5 * (cos(b) + sin(b)); R->hmin = ha < hb ? ha : hb;
}
static void row_sup(Row *R) {
    R->sup[0] = support(&R->P, R->ux, R->uy); R->sup[1] = support(&R->P, -R->uy, R->ux);
    R->sup[2] = support(&R->P, -R->ux, -R->uy); R->sup[3] = support(&R->P, R->uy, -R->ux);
}
static void row_wall(Row *R) {
    clip(&R->P, 1, 0, LO + R->hmin); clip(&R->P, -1, 0, -(HI - R->hmin));
    clip(&R->P, 0, 1, LO + R->hmin); clip(&R->P, 0, -1, -(HI - R->hmin));
}
/* initial polygon for owner with mark (mx,my): centre within contracted own-norm of mark */
static void row_init(Row *R, double mx, double my, double a, double b) {
    row_setang(R, a, b); double del = 0.5 * (b - a); double rho = 0.5 * WCON * (cos(del) + sin(del));
    double ux = R->ux, uy = R->uy; Poly *P = &R->P; P->n = 4;
    double sx[4] = { 1, -1, -1, 1 }, sy[4] = { 1, 1, -1, -1 };
    for (int k = 0; k < 4; k++) { P->v[k].x = mx + rho * (sx[k] * ux - sy[k] * uy); P->v[k].y = my + rho * (sx[k] * uy + sy[k] * ux); }
    row_wall(R); memset(R->hint, 0, sizeof R->hint);
    if (R->P.n >= 3) row_sup(R);
}

/* state for a kernel test on row A */
typedef struct { int n; double tprev[MAXV], tnext[MAXV]; unsigned char in[MAXV]; int nin; } KS;
static inline void ks_init(KS *k, const Poly *P) { k->n = P->n; k->nin = P->n; for (int i = 0; i < P->n; i++) { k->in[i] = 1; k->tprev[i] = 1; k->tnext[i] = 1; } }
/* apply open half-plane n.c > t */
static inline void ks_half(KS *k, const Poly *P, double nx, double ny, double t) {
    double d[MAXV]; int n = P->n;
    for (int i = 0; i < n; i++) d[i] = nx * P->v[i].x + ny * P->v[i].y - t;
    for (int i = 0; i < n; i++) {
        if (!k->in[i]) continue;
        if (d[i] <= 1e-12) { k->in[i] = 0; k->nin--; continue; }
        double dp = d[i == 0 ? n - 1 : i - 1], dn = d[i == n - 1 ? 0 : i + 1];
        if (dp < d[i]) { double s = d[i] / (d[i] - dp); if (s < k->tprev[i]) k->tprev[i] = s; }
        if (dn < d[i]) { double s = d[i] / (d[i] - dn); if (s < k->tnext[i]) k->tnext[i] = s; }
    }
}
/* apply result: returns 0 nothing, 1 cut, 2 kill */
static int ks_apply(KS *k, Row *A, double minfrac) {
    Poly *P = &A->P; int n = P->n;
    if (k->nin == 0) return 0;
    if (k->nin == n) return 2;
    Poly Q; Q.n = 0; const double SAFE = 1.0 - 1e-9;
    for (int i = 0; i < n; i++) {
        int ip = i == 0 ? n - 1 : i - 1, inx = i == n - 1 ? 0 : i + 1;
        if (!k->in[i]) { Q.v[Q.n++] = P->v[i]; continue; }
        if (!k->in[ip]) { double s = k->tprev[i] * SAFE; V2 m = { P->v[i].x + s * (P->v[ip].x - P->v[i].x), P->v[i].y + s * (P->v[ip].y - P->v[i].y) }; Q.v[Q.n++] = m; }
        if (!k->in[inx]) { double s = k->tnext[i] * SAFE; V2 m = { P->v[i].x + s * (P->v[inx].x - P->v[i].x), P->v[i].y + s * (P->v[inx].y - P->v[i].y) }; Q.v[Q.n++] = m; }
        if (Q.n >= MAXV - 2) return 0;
    }
    double a0 = poly_area(P), a1 = poly_area(&Q);
    if (a1 > a0 * (1.0 - minfrac)) return 0;
    *P = Q; simplify(P);
    if (P->n < 3 || poly_area(P) < 1e-14) return 2;
    row_sup(A);
    return 1;
}

static double MINFRAC = 0.02;

/* kernel of row A (owner i) against owner j. returns 0/1/2 */
static int cut_pair(int i, Row *A, int j) {
    Owner *oj = &own[j]; KS k; ks_init(&k, &A->P);
    double ax = A->ux, ay = A->uy, ra = A->r;
    double tA[4] = { -1e300, -1e300, -1e300, -1e300 };   /* bounds for A-frame normals */
    const double nAx[4] = { ax, -ay, -ax, ay }, nAy[4] = { ay, ax, -ay, -ax };
    int nb = oj->n; int h = A->hint[j]; if (h >= nb) h = 0;
    n_pair++;
    for (int q = 0; q < nb; q++) {
        int bi = (q == 0) ? h : (q <= h ? q - 1 : q);
        Row *B = &oj->rows[bi];
        double bx = B->ux, by = B->uy, rb = B->r;
        double cs = fabs(ax * bx + ay * by), sn = fabs(ax * by - ay * bx); double s = cs + sn;
        /* B-frame normals: n.cA > h_B(n) - rb - ra*s */
        double nBx[4] = { bx, -by, -bx, by }, nBy[4] = { by, bx, -by, -bx };
        for (int m = 0; m < 4; m++) {
            ks_half(&k, &A->P, nBx[m], nBy[m], B->sup[m] - rb - ra * s);
            if (k.nin == 0) { A->hint[j] = bi; return 0; }
        }
        for (int m = 0; m < 4; m++) {
            double t = support(&B->P, nAx[m], nAy[m]) - rb * s - ra;
            if (t > tA[m]) { tA[m] = t; ks_half(&k, &A->P, nAx[m], nAy[m], t); if (k.nin == 0) { A->hint[j] = bi; return 0; } }
        }
    }
    return ks_apply(&k, A, MINFRAC);
}
/* forbidden region: an assigned mark of another owner lies in the open core */
static int cut_mark(Row *A, double mx, double my) {
    KS k; ks_init(&k, &A->P); double ax = A->ux, ay = A->uy, ra = A->r;
    const double nAx[4] = { ax, -ay, -ax, ay }, nAy[4] = { ay, ax, -ay, -ax };
    for (int m = 0; m < 4; m++) { ks_half(&k, &A->P, nAx[m], nAy[m], nAx[m] * mx + nAy[m] * my - ra); if (k.nin == 0) return 0; }
    return ks_apply(&k, A, MINFRAC);
}
static void row_remove(Owner *o, int k) { o->rows[k] = o->rows[--o->n]; }

static int near_owner[MAXO][MAXO];

/* one sweep over all owners; returns number of changes, or -1 if an owner became empty */
static int sweep(void) {
    int changes = 0;
    for (int i = 0; i < NO; i++) {
        Owner *o = &own[i];
        for (int k = 0; k < o->n; k++) {
            Row *A = &o->rows[k]; int dead = 0;
            for (int j = 0; j < NO && !dead; j++) {
                if (j == i) continue;
                if (hypot(own[j].mx - o->mx, own[j].my - o->my) < 1.6) {
                    int r = cut_mark(A, own[j].mx, own[j].my);
                    if (r == 2) { dead = 1; break; } if (r == 1) { changes++; n_cut++; }
                }
                if (!near_owner[i][j]) continue;
                int r = cut_pair(i, A, j);
                if (r == 2) { dead = 1; break; } if (r == 1) { changes++; n_cut++; }
            }
            if (dead) { row_remove(o, k); k--; n_kill++; changes++; if (o->n == 0) return -1; }
        }
    }
    return changes;
}
static void split_all(double width) {
    for (int i = 0; i < NO; i++) {
        Owner *o = &own[i]; int n0 = o->n;
        for (int k = 0; k < n0; k++) {
            if (o->rows[k].b - o->rows[k].a <= width * 1.0000001) continue;
            if (o->n == o->cap) { o->cap *= 2; o->rows = realloc(o->rows, o->cap * sizeof(Row)); }
            Row *A = &o->rows[k]; Row *B = &o->rows[o->n++]; *B = *A;
            double mid = 0.5 * (A->a + A->b);
            row_setang(A, A->a, mid); row_setang(B, mid, B->b);
            row_wall(A); row_wall(B);
            int deadA = A->P.n < 3, deadB = B->P.n < 3;
            if (!deadA) row_sup(A); if (!deadB) row_sup(B);
            if (deadB) o->n--;
            if (deadA) { if (!deadB) { *A = *B; o->n--; } else { /* both dead */ o->rows[k] = o->rows[--o->n]; if (o->n < n0) { n0 = o->n; } k--; } }
        }
    }
}
static void report(const char *tag) {
    printf("%s rows:", tag); long tot = 0; double vol = 0;
    for (int i = 0; i < NO; i++) { printf(" %d", own[i].n); tot += own[i].n; for (int k = 0; k < own[i].n; k++) vol += poly_area(&own[i].rows[k].P) * (own[i].rows[k].b - own[i].rows[k].a); }
    printf("  total=%ld vol=%.4g cuts=%ld kills=%ld pairs=%ld\n", tot, vol, n_cut, n_kill, n_pair); fflush(stdout);
}
static void detail(void) {
    for (int i = 0; i < NO; i++) {
        Owner *o = &own[i]; double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9, a0 = 1e9, a1 = -1e9;
        for (int k = 0; k < o->n; k++) { Row *R = &o->rows[k]; if (R->a < a0) a0 = R->a; if (R->b > a1) a1 = R->b;
            for (int v = 0; v < R->P.n; v++) { double x = R->P.v[v].x, y = R->P.v[v].y; if (x < x0) x0 = x; if (x > x1) x1 = x; if (y < y0) y0 = y; if (y > y1) y1 = y; } }
        printf("  owner %2d mark(%.3f,%.3f) rows=%4d x[%.5f,%.5f] y[%.5f,%.5f] ang[%.3f,%.3f]deg\n", i, o->mx, o->my, o->n, x0 - LO, x1 - LO, y0 - LO, y1 - LO, a0 * 180 / M_PI, a1 * 180 / M_PI);
    }
}
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: sqprop instance [min_width_deg] [minfrac]\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("open"); return 2; }
    double minw = argc > 2 ? atof(argv[2]) : 0.1; if (argc > 3) MINFRAC = atof(argv[3]);
    if (fscanf(f, "%lf %lf %lf %d", &LO, &HI, &WCON, &nmarks_all) != 4) return 2;
    NO = 0;
    for (int m = 0; m < nmarks_all; m++) {
        if (fscanf(f, "%lf %lf %d", &allmx[m], &allmy[m], &assigned[m]) != 3) return 2;
        if (assigned[m]) { own[NO].mx = allmx[m]; own[NO].my = allmy[m]; NO++; }
    }
    fclose(f);
    int N0 = 8; double w0 = (M_PI / 2) / N0;
    for (int i = 0; i < NO; i++) {
        Owner *o = &own[i]; o->cap = 64; o->rows = malloc(o->cap * sizeof(Row)); o->n = 0;
        for (int k = 0; k < N0; k++) { Row R; row_init(&R, o->mx, o->my, k * w0, (k + 1) * w0); if (R.P.n >= 3) o->rows[o->n++] = R; }
        for (int j = 0; j < NO; j++) near_owner[i][j] = 0;
    }
    for (int i = 0; i < NO; i++) for (int j = 0; j < NO; j++) near_owner[i][j] = (i != j) && hypot(own[i].mx - own[j].mx, own[i].my - own[j].my) < 3.0;
    printf("container [%g,%g] side %.6f  owners %d  w=%g\n", LO, HI, HI - LO, NO, WCON);
    double width = w0; int status = 0;
    for (int round = 0; ; round++) {
        for (int it = 0; it < 200; it++) { int c = sweep(); if (c < 0) { status = -1; break; } if (c == 0) break; }
        char tag[64]; snprintf(tag, sizeof tag, "round %2d width %.4fdeg", round, width * 180 / M_PI); report(tag);
        if (status < 0) { printf("INFEASIBLE (an owner has no rows)\n"); break; }
        if (width * 180 / M_PI <= minw) { printf("STOP at min width\n"); detail(); break; }
        width *= 0.5; split_all(width);
    }
    return 0;
}
