/* captest.c -- numerical search for two disjoint unit squares (inside the quadrant x,y>=0, i.e. near
 * a corner/wall of the container) whose centres both lie in a given convex cell.  Exploration only.
 * usage: captest nv x1 y1 ... ; prints the best separation gap found (>0 => cell is NOT capacity-one). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int nv; static double vx[16], vy[16];
static int inside(double x, double y) { for (int i = 0; i < nv; i++) { int j = (i + 1) % nv; if ((vx[j] - vx[i]) * (y - vy[i]) - (vy[j] - vy[i]) * (x - vx[i]) < -1e-12) return 0; } return 1; }
static double hh(double t) { return 0.5 * (fabs(cos(t)) + fabs(sin(t))); }
static void corners(double x, double y, double t, double *cx, double *cy) { double c = cos(t), s = sin(t); double a[4] = { 1, -1, -1, 1 }, b[4] = { 1, 1, -1, -1 }; for (int k = 0; k < 4; k++) { cx[k] = x + 0.5 * (a[k] * c - b[k] * s); cy[k] = y + 0.5 * (a[k] * s + b[k] * c); } }
static double gap(const double *z) {
    double ax[4], ay[4], bx[4], by[4]; corners(z[0], z[1], z[2], ax, ay); corners(z[3], z[4], z[5], bx, by); double best = -1e9;
    for (int w = 0; w < 2; w++) { double t = w ? z[5] : z[2]; for (int k = 0; k < 4; k++) { double nx = cos(t + k * M_PI / 2), ny = sin(t + k * M_PI / 2), ma = -1e9, mb = 1e9;
        for (int i = 0; i < 4; i++) { double d = nx * ax[i] + ny * ay[i]; if (d > ma) ma = d; d = nx * bx[i] + ny * by[i]; if (d < mb) mb = d; } if (mb - ma > best) best = mb - ma; } }
    return best;
}
static int feas(const double *z) { for (int w = 0; w < 2; w++) { double x = z[3 * w], y = z[3 * w + 1], h = hh(z[3 * w + 2]); if (!inside(x, y) || x < h || y < h) return 0; } return 1; }
static double rnd(void) { return rand() / (double)RAND_MAX; }
int main(int argc, char **argv) {
    nv = atoi(argv[1]); double x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
    for (int i = 0; i < nv; i++) { vx[i] = atof(argv[2 + 2 * i]); vy[i] = atof(argv[3 + 2 * i]); if (vx[i] < x0) x0 = vx[i]; if (vx[i] > x1) x1 = vx[i]; if (vy[i] < y0) y0 = vy[i]; if (vy[i] > y1) y1 = vy[i]; }
    double best = -1e9, bz[6]; srand(12345); int starts = argc > 2 + 2 * nv ? atoi(argv[2 + 2 * nv]) : 20000;
    for (int s = 0; s < starts; s++) {
        double z[6]; for (int tries = 0; tries < 200; tries++) { for (int w = 0; w < 2; w++) { z[3 * w] = x0 + rnd() * (x1 - x0); z[3 * w + 1] = y0 + rnd() * (y1 - y0); z[3 * w + 2] = rnd() * M_PI / 2; } if (feas(z)) break; }
        if (!feas(z)) continue; double g = gap(z), step = 0.2;
        while (step > 1e-7) { int imp = 0; for (int it = 0; it < 60; it++) { double y[6]; for (int i = 0; i < 6; i++) y[i] = z[i] + (rnd() < 0.5 ? step * (2 * rnd() - 1) : 0); if (!feas(y)) continue; double gy = gap(y); if (gy > g) { g = gy; for (int i = 0; i < 6; i++) z[i] = y[i]; imp = 1; } } if (!imp) step *= 0.5; }
        if (g > best) { best = g; for (int i = 0; i < 6; i++) bz[i] = z[i]; }
    }
    printf("best gap %.6f at p1=(%.4f,%.4f) th1=%.2f  p2=(%.4f,%.4f) th2=%.2f\n", best, bz[0], bz[1], bz[2] * 180 / M_PI, bz[3], bz[4], bz[5] * 180 / M_PI);
    return 0;
}
