/* sqprop2.c -- FLOAT PROTOTYPE (not rigorous): angle-row arc consistency + DFS branching.
 * Owners have a convex cell polygon for their centre.  See sqprop.c for the kernel idea. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXV 28
#define MAXO 20
typedef struct { double x, y; } V2;
typedef struct { int n; V2 v[MAXV]; } Poly;
typedef struct {
    double a, b, ux, uy, r, hmin;
    Poly P; double sup[4];
    unsigned short hint[MAXO];
} Row;
typedef struct { int n, cap; Row *rows; unsigned ver; int act, stall; double vol; } Owner;
typedef struct { Owner o[MAXO]; unsigned seen[MAXO][MAXO]; } State;

static int NO; static double LO, HI;
static Poly cell[MAXO];
static int nearo[MAXO][MAXO];
static long n_cut, n_kill, n_pair, n_node, n_leafdead, n_leafopen;
static double MINFRAC = 0.02, WMIN_DEG = 0.05, EXT_STOP = 2e-3, WRATIO = 0.25;
static int MAXDEPTH = 60, VERB = 1; static double WROOT_DEG = 11.25;

static double poly_area(const Poly *P) { double s = 0; for (int i = 0; i < P->n; i++) { int j = (i + 1) % P->n; s += P->v[i].x * P->v[j].y - P->v[j].x * P->v[i].y; } return 0.5 * s; }
static double support(const Poly *P, double nx, double ny) { double m = -1e300; for (int i = 0; i < P->n; i++) { double d = nx * P->v[i].x + ny * P->v[i].y; if (d > m) m = d; } return m; }
static void clip(Poly *P, double nx, double ny, double t) {   /* keep n.c >= t */
    Poly Q; Q.n = 0; int n = P->n;
    for (int i = 0; i < n; i++) {
        V2 p = P->v[i], q = P->v[(i + 1) % n];
        double dp = nx * p.x + ny * p.y - t, dq = nx * q.x + ny * q.y - t;
        if (dp >= 0 && Q.n < MAXV) Q.v[Q.n++] = p;
        if (((dp > 0 && dq < 0) || (dp < 0 && dq > 0)) && Q.n < MAXV) { double s = dp / (dp - dq); V2 m = { p.x + s * (q.x - p.x), p.y + s * (q.y - p.y) }; Q.v[Q.n++] = m; }
    }
    *P = Q;
}
static void simplify(Poly *P) {
    Poly Q; Q.n = 0;
    for (int i = 0; i < P->n; i++) { V2 p = P->v[i], q = P->v[(i + 1) % P->n]; if (fabs(p.x - q.x) + fabs(p.y - q.y) > 1e-13) Q.v[Q.n++] = p; }
    *P = Q;
    while (P->n > 14) {
        int n = P->n, best = -1; double bl = 1e300;
        for (int i = 0; i < n; i++) { V2 p = P->v[i], q = P->v[(i + 1) % n]; double l = hypot(q.x - p.x, q.y - p.y); if (l < bl) { bl = l; best = i; } }
        int i0 = (best + n - 1) % n, i1 = best, i2 = (best + 1) % n, i3 = (best + 2) % n;
        V2 a = P->v[i0], b = P->v[i1], c = P->v[i2], d = P->v[i3];
        double d1x = b.x - a.x, d1y = b.y - a.y, d2x = c.x - d.x, d2y = c.y - d.y, den = d1x * d2y - d1y * d2x;
        if (fabs(den) < 1e-14) break;
        double s = ((d.x - a.x) * d2y - (d.y - a.y) * d2x) / den;
        if (s < 1.0 || s > 50) break;
        V2 m = { a.x + s * d1x, a.y + s * d1y }; Poly R; R.n = 0;
        for (int k = 0; k < n; k++) { if (k == i1) R.v[R.n++] = m; else if (k != i2) R.v[R.n++] = P->v[k]; }
        *P = R;
    }
}
static void row_setang(Row *R, double a, double b) {
    R->a = a; R->b = b; double mid = 0.5 * (a + b), del = 0.5 * (b - a);
    R->ux = cos(mid); R->uy = sin(mid); R->r = 0.5 / (cos(del) + sin(del));
    double ha = 0.5 * (cos(a) + sin(a)), hb = 0.5 * (cos(b) + sin(b)); R->hmin = ha < hb ? ha : hb;
}
static void row_sup(Row *R) { R->sup[0] = support(&R->P, R->ux, R->uy); R->sup[1] = support(&R->P, -R->uy, R->ux); R->sup[2] = support(&R->P, -R->ux, -R->uy); R->sup[3] = support(&R->P, R->uy, -R->ux); }
static void row_wall(Row *R) { clip(&R->P, 1, 0, LO + R->hmin); clip(&R->P, -1, 0, -(HI - R->hmin)); clip(&R->P, 0, 1, LO + R->hmin); clip(&R->P, 0, -1, -(HI - R->hmin)); }
static int row_ok(Row *R) { return R->P.n >= 3 && poly_area(&R->P) > 1e-13; }

typedef struct { int n; double tprev[MAXV], tnext[MAXV]; unsigned char in[MAXV]; int nin; } KS;
static inline void ks_init(KS *k, const Poly *P) { k->n = P->n; k->nin = P->n; for (int i = 0; i < P->n; i++) { k->in[i] = 1; k->tprev[i] = 1; k->tnext[i] = 1; } }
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
static int ks_apply(KS *k, Row *A) {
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
    if (a1 > a0 * (1.0 - MINFRAC)) return 0;
    *P = Q; simplify(P);
    if (!row_ok(A)) return 2;
    row_sup(A); return 1;
}
static int cut_pair(Row *A, const Owner *oj, int j) {
    KS k; ks_init(&k, &A->P);
    double ax = A->ux, ay = A->uy, ra = A->r;
    double tA[4] = { -1e300, -1e300, -1e300, -1e300 };
    const double nAx[4] = { ax, -ay, -ax, ay }, nAy[4] = { ay, ax, -ay, -ax };
    int nb = oj->n; int h = A->hint[j]; if (h >= nb) h = 0;
    n_pair++;
    for (int q = 0; q < nb; q++) {
        int bi = (q == 0) ? h : (q <= h ? q - 1 : q);
        const Row *B = &oj->rows[bi];
        double bx = B->ux, by = B->uy, rb = B->r;
        double s = fabs(ax * bx + ay * by) + fabs(ax * by - ay * bx);
        double nBx[4] = { bx, -by, -bx, by }, nBy[4] = { by, bx, -by, -bx };
        for (int m = 0; m < 4; m++) { ks_half(&k, &A->P, nBx[m], nBy[m], B->sup[m] - rb - ra * s); if (k.nin == 0) { A->hint[j] = bi; return 0; } }
        for (int m = 0; m < 4; m++) {
            double t = support(&B->P, nAx[m], nAy[m]) - rb * s - ra;
            if (t > tA[m]) { tA[m] = t; ks_half(&k, &A->P, nAx[m], nAy[m], t); if (k.nin == 0) { A->hint[j] = bi; return 0; } }
        }
    }
    return ks_apply(&k, A);
}
/* propagate to fixpoint. returns -1 if some owner is empty */
static int propagate(State *S) {
    for (int guard = 0; guard < 100000; guard++) {
        int any = 0;
        for (int i = 0; i < NO; i++) {
            Owner *o = &S->o[i];
            for (int j = 0; j < NO; j++) {
                if (!nearo[i][j] || S->seen[i][j] == S->o[j].ver) continue;
                unsigned vj = S->o[j].ver; int changed = 0;
                for (int k = 0; k < o->n; k++) {
                    int r = cut_pair(&o->rows[k], &S->o[j], j);
                    if (r == 1) { n_cut++; o->act++; changed = 1; k--; continue; }   /* retry same row vs j until no cut */
                    if (r == 2) { o->rows[k] = o->rows[--o->n]; n_kill++; o->act++; changed = 1; k--; if (o->n == 0) return -1; }
                }
                S->seen[i][j] = vj;
                if (changed) { o->ver++; any = 1; }
            }
        }
        if (!any) return 0;
    }
    return 0;
}
static void owner_push(Owner *o, const Row *R) { if (o->n == o->cap) { o->cap = o->cap ? o->cap * 2 : 16; o->rows = realloc(o->rows, o->cap * sizeof(Row)); } o->rows[o->n++] = *R; }
/* split rows of owner i wider than width (radians). returns -1 if the owner became empty */
static int split_owner(State *S, int i, double width) {
    Owner *o = &S->o[i]; int n0 = o->n, ch = 0; Owner t = *o; t.n = 0; t.cap = 0; t.rows = NULL;
    for (int k = 0; k < n0; k++) {
        Row *A = &o->rows[k];
        if (A->b - A->a <= width * 1.0000001) { owner_push(&t, A); continue; }
        Row B = *A, C = *A; double mid = 0.5 * (A->a + A->b); ch = 1;
        row_setang(&B, A->a, mid); row_setang(&C, mid, A->b); row_wall(&B); row_wall(&C);
        if (row_ok(&B)) { row_sup(&B); owner_push(&t, &B); }
        if (row_ok(&C)) { row_sup(&C); owner_push(&t, &C); }
    }
    free(o->rows); o->rows = t.rows; o->n = t.n; o->cap = t.cap;
    if (ch) o->ver++;
    return o->n == 0 ? -1 : 0;
}
static double owner_vol(const Owner *o) { double v = 0; for (int k = 0; k < o->n; k++) v += poly_area(&o->rows[k].P) * (o->rows[k].b - o->rows[k].a); return v; }
static double VOLRATIO = 0.9;
static double owner_width(const Owner *o) { double w = 0; for (int k = 0; k < o->n; k++) { double d = o->rows[k].b - o->rows[k].a; if (d > w) w = d; } return w; }
static double maxwidth(const State *S) { double w = 0; for (int i = 0; i < NO; i++) for (int k = 0; k < S->o[i].n; k++) { double d = S->o[i].rows[k].b - S->o[i].rows[k].a; if (d > w) w = d; } return w; }
static void bbox(const Owner *o, double *x0, double *x1, double *y0, double *y1, double *a0, double *a1) {
    *x0 = *y0 = *a0 = 1e9; *x1 = *y1 = *a1 = -1e9;
    for (int k = 0; k < o->n; k++) { const Row *R = &o->rows[k]; if (R->a < *a0) *a0 = R->a; if (R->b > *a1) *a1 = R->b;
        for (int v = 0; v < R->P.n; v++) { double x = R->P.v[v].x, y = R->P.v[v].y; if (x < *x0) *x0 = x; if (x > *x1) *x1 = x; if (y < *y0) *y0 = y; if (y > *y1) *y1 = y; } }
}
static void state_copy(State *D, const State *S) {
    memcpy(D->seen, S->seen, sizeof S->seen);
    for (int i = 0; i < NO; i++) { D->o[i].n = S->o[i].n; D->o[i].cap = S->o[i].n ? S->o[i].n : 1; D->o[i].ver = S->o[i].ver; D->o[i].rows = malloc(D->o[i].cap * sizeof(Row)); memcpy(D->o[i].rows, S->o[i].rows, S->o[i].n * sizeof(Row)); }
}
static void state_free(State *S) { for (int i = 0; i < NO; i++) free(S->o[i].rows); }
static long totrows(const State *S) { long t = 0; for (int i = 0; i < NO; i++) t += S->o[i].n; return t; }
static void detail(const State *S) {
    for (int i = 0; i < NO; i++) { double x0, x1, y0, y1, a0, a1; bbox(&S->o[i], &x0, &x1, &y0, &y1, &a0, &a1);
        printf("  owner %2d rows=%5d x[%.5f,%.5f] y[%.5f,%.5f] ang[%.3f,%.3f]\n", i, S->o[i].n, x0 - LO, x1 - LO, y0 - LO, y1 - LO, a0 * 180 / M_PI, a1 * 180 / M_PI); }
}
/* refine+propagate until dead or row width <= wtarget. returns -1 dead */
static long totrows(const State *S);
static double WBASE_DEG = 0.7; static int STALLMAX = 2;
/* adaptive refinement: every owner down to max(wtarget, base); below base only owners with activity */
static int settle(State *S, double wtarget, int verb) {
    double wbase = WBASE_DEG * M_PI / 180;
    for (int i = 0; i < NO; i++) { S->o[i].act = 0; S->o[i].stall = 0; S->o[i].vol = owner_vol(&S->o[i]); }
    for (int round = 0; ; round++) {
        if (propagate(S) < 0) return -1;
        int nsplit = 0; double wmaxall = 0, wminall = 1e9;
        for (int i = 0; i < NO; i++) {
            Owner *o = &S->o[i]; double w = owner_width(o);
            if (w > wmaxall) wmaxall = w; if (w < wminall) wminall = w;
            double v = owner_vol(o); if (v < VOLRATIO * o->vol) o->stall = 0; else o->stall++; o->vol = v;
        }
        if (verb >= 2) { printf("   settle r%d width[%.4f,%.4f]deg rows=%ld cuts=%ld kills=%ld  act:", round, wminall * 180 / M_PI, wmaxall * 180 / M_PI, totrows(S), n_cut, n_kill); for (int i = 0; i < NO; i++) printf(" %d", S->o[i].act > 99 ? 99 : S->o[i].act); printf("\n"); if (verb >= 3) { printf("      rows:"); for (int i = 0; i < NO; i++) printf(" %d", S->o[i].n); printf("\n"); } fflush(stdout); }
        if (verb >= 3 && wmaxall <= wtarget * 1.0000001) detail(S);
        for (int i = 0; i < NO; i++) {
            Owner *o = &S->o[i]; double w = owner_width(o); int want = 0;
            if (w > wtarget * 1.0000001) { if (w > wbase * 1.0000001) want = 1; else if (o->stall < STALLMAX) want = 1; }
            o->act = 0;
            if (want) { if (split_owner(S, i, w * 0.5) < 0) return -1; nsplit++; }
        }
        if (!nsplit) return 0;
    }
}
static int solve(State *S, int depth, double wtarget) {
    n_node++;
    if (settle(S, wtarget, depth == 0 ? VERB : 0) < 0) { n_leafdead++; return 0; }
    if (VERB >= 2 && depth == 0) detail(S);
    /* choose owner with largest extent */
    double best = 0; int bi = -1, bdim = 0; double bmid = 0;
    for (int i = 0; i < NO; i++) { double x0, x1, y0, y1, a0, a1; bbox(&S->o[i], &x0, &x1, &y0, &y1, &a0, &a1);
        if (x1 - x0 > best) { best = x1 - x0; bi = i; bdim = 0; bmid = 0.5 * (x0 + x1); }
        if (y1 - y0 > best) { best = y1 - y0; bi = i; bdim = 1; bmid = 0.5 * (y0 + y1); } }
    if (VERB && depth <= 3) { printf("%*snode d=%d rows=%ld maxext=%.4f owner %d dim %d  (nodes=%ld dead=%ld open=%ld)\n", depth, "", depth, totrows(S), best, bi, bdim, n_node, n_leafdead, n_leafopen); fflush(stdout); }
    if (best < EXT_STOP || depth >= MAXDEPTH) { n_leafopen++; if (n_leafopen <= 3) { printf("OPEN leaf depth %d maxext %.5f\n", depth, best); detail(S); } return 1; }
    /* angle target follows the spatial extent */
    double wt = best * 0.5 * WRATIO; double wmin = WMIN_DEG * M_PI / 180; if (wt < wmin) wt = wmin; if (wt > wtarget) wt = wtarget;
    int open = 0;
    for (int side = 0; side < 2; side++) {
        State C; state_copy(&C, S); Owner *o = &C.o[bi]; int m = 0;
        for (int k = 0; k < o->n; k++) { Row R = o->rows[k];
            if (bdim == 0) clip(&R.P, side ? 1 : -1, 0, side ? bmid : -bmid); else clip(&R.P, 0, side ? 1 : -1, side ? bmid : -bmid);
            if (row_ok(&R)) { row_sup(&R); o->rows[m++] = R; } }
        o->n = m; o->ver++;
        if (m == 0) { n_node++; n_leafdead++; } else open += solve(&C, depth + 1, wt);
        state_free(&C);
    }
    return open;
}
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: sqprop2 instance [wmin_deg] [ext_stop] [wratio] [minfrac] [maxdepth] [verb]\n"); return 2; }
    FILE *f = fopen(argv[1], "r"); if (!f) { perror("open"); return 2; }
    if (argc > 2) WMIN_DEG = atof(argv[2]); if (argc > 3) EXT_STOP = atof(argv[3]); if (argc > 4) WRATIO = atof(argv[4]);
    if (argc > 5) MINFRAC = atof(argv[5]); if (argc > 6) MAXDEPTH = atoi(argv[6]); if (argc > 7) VERB = atoi(argv[7]); if (argc > 8) WROOT_DEG = atof(argv[8]); if (argc > 9) WBASE_DEG = atof(argv[9]); if (argc > 10) STALLMAX = atoi(argv[10]); if (argc > 11) VOLRATIO = atof(argv[11]);
    if (fscanf(f, "%lf %lf %d", &LO, &HI, &NO) != 3) return 2;
    for (int i = 0; i < NO; i++) { if (fscanf(f, "%d", &cell[i].n) != 1) return 2; for (int k = 0; k < cell[i].n; k++) if (fscanf(f, "%lf %lf", &cell[i].v[k].x, &cell[i].v[k].y) != 2) return 2; }
    fclose(f);
    State S; memset(&S, 0, sizeof S); int N0 = 8; double w0 = (M_PI / 2) / N0;
    for (int i = 0; i < NO; i++) {
        double cx = 0, cy = 0; for (int k = 0; k < cell[i].n; k++) { cx += cell[i].v[k].x; cy += cell[i].v[k].y; } cx /= cell[i].n; cy /= cell[i].n;
        for (int j = 0; j < NO; j++) { double dx = 0, dy = 0; for (int k = 0; k < cell[j].n; k++) { dx += cell[j].v[k].x; dy += cell[j].v[k].y; } dx /= cell[j].n; dy /= cell[j].n; nearo[i][j] = (i != j) && hypot(cx - dx, cy - dy) < 2.6; S.seen[i][j] = (unsigned)-1; }
        for (int k = 0; k < N0; k++) { Row R; memset(&R, 0, sizeof R); row_setang(&R, k * w0, (k + 1) * w0); R.P = cell[i]; row_wall(&R); if (row_ok(&R)) { row_sup(&R); owner_push(&S.o[i], &R); } }
        if (S.o[i].n == 0) { printf("RESULT dead-at-init owner %d\n", i); return 0; }
    }
    { const char *e = getenv("RESTRICT"); /* "owner:amin:amax,..." degrees */
      while (e && *e) { int ow; double a0, a1; if (sscanf(e, "%d:%lf:%lf", &ow, &a0, &a1) != 3) break;
        Owner *o = &S.o[ow]; double w = owner_width(o);
        while (w > 0.3 * M_PI / 180) { split_owner(&S, ow, w * 0.5); w = owner_width(o); }
        int m = 0; for (int k = 0; k < o->n; k++) { double mid = 0.5 * (o->rows[k].a + o->rows[k].b) * 180 / M_PI; if (mid >= a0 && mid <= a1) o->rows[m++] = o->rows[k]; } o->n = m; o->ver++;
        printf("restrict owner %d to [%g,%g]deg: %d rows\n", ow, a0, a1, m);
        e = strchr(e, ','); if (e) e++; } }
    int open = solve(&S, 0, WROOT_DEG * M_PI / 180);
    printf("RESULT %s nodes=%ld dead=%ld open=%ld cuts=%ld kills=%ld pairs=%ld\n", open ? "OPEN" : "INFEASIBLE", n_node, n_leafdead, n_leafopen, n_cut, n_kill, n_pair);
    return 0;
}
