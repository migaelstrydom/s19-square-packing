"""Numerical probe (NOT rigorous): for a 19-of-25 cell mask at container side L, estimate the largest
square side t such that 19 squares of side t fit in [0,L]^2 with centres in the mask's cells.
t_max < 1 suggests the mask is infeasible; 1 - t_max is the margin.  Method: penalty energy + L-BFGS,
inflating t in steps (continuation), several random starts."""
import sys, math, numpy as np, os
from scipy.optimize import minimize
sys.path.insert(0, 'explore')
from layout import Layout, LG_of, ONE
from census import cells_of, show

def setup(Ls, cells):
    lay = Layout(LG_of(Ls)); L = lay.LG / ONE
    hps = []; cen = []
    for i, c in enumerate(cells):
        for (a, b, q) in lay.cells[c]:
            n = math.hypot(a, b); hps.append((i, a / n, b / n, q / ONE / n))
        v = lay.verts(c); cen.append((float(sum(p[0] for p in v)) / len(v) / ONE, float(sum(p[1] for p in v)) / len(v) / ONE))
    return L, np.array(hps), np.array(cen)

class Prob:
    def __init__(self, L, hps, n):
        self.L = L; self.n = n; self.I, self.J = np.triu_indices(n, 1)
        self.hi = hps[:, 0].astype(int); self.ha = hps[:, 1]; self.hb = hps[:, 2]; self.hq = hps[:, 3]
    def energy(self, z, t):
        n = self.n; I, J = self.I, self.J; L = self.L
        x = z[0:n]; y = z[n:2 * n]; th = z[2 * n:3 * n]
        c = np.cos(th); s = np.sin(th)
        dx = x[J] - x[I]; dy = y[J] - y[I]; d = th[J] - th[I]; cd = np.cos(d); sd = np.sin(d)
        k = 0.5 * t * (1 + np.abs(cd) + np.abs(sd)); dk = 0.5 * t * (-np.sign(cd) * sd + np.sign(sd) * cd)
        P = np.stack([c[I] * dx + s[I] * dy, -s[I] * dx + c[I] * dy, c[J] * dx + s[J] * dy, -s[J] * dx + c[J] * dy])   # 4 x m
        A = np.abs(P); ax = np.argmax(A, axis=0); m = len(I); ar = np.arange(m)
        g = A[ax, ar] - k; viol = np.minimum(g, 0.0); E = np.sum(viol ** 2)
        gx = np.zeros(n); gy = np.zeros(n); gt = np.zeros(n)
        act = viol < 0
        if act.any():
            sg = np.sign(P[ax, ar])
            ux = np.where(ax == 0, c[I], np.where(ax == 1, -s[I], np.where(ax == 2, c[J], -s[J])))
            uy = np.where(ax == 0, s[I], np.where(ax == 1, c[I], np.where(ax == 2, s[J], c[J])))
            # d(proj)/d(theta of the axis owner): rotate axis by +90deg => u' = (-uy, ux)
            dpth = -uy * dx + ux * dy
            w = 2 * viol                      # dE/dg
            np.add.at(gx, J, w * sg * ux); np.add.at(gx, I, -w * sg * ux)
            np.add.at(gy, J, w * sg * uy); np.add.at(gy, I, -w * sg * uy)
            own_I = ax < 2
            np.add.at(gt, I, np.where(own_I, w * sg * dpth, 0.0)); np.add.at(gt, J, np.where(~own_I, w * sg * dpth, 0.0))
            np.add.at(gt, J, -w * dk); np.add.at(gt, I, w * dk)
        ac = np.abs(c); as_ = np.abs(s); h = 0.5 * t * (ac + as_); dh = 0.5 * t * (-np.sign(c) * s + np.sign(s) * c)
        for (val, sx, isx) in ((x - h, 1, True), (L - h - x, -1, True), (y - h, 1, False), (L - h - y, -1, False)):
            v = np.minimum(val, 0.0); E += np.sum(v ** 2)
            if isx: gx += 2 * v * sx
            else: gy += 2 * v * sx
            gt += 2 * v * (-dh)
        cv = np.minimum(self.hq - self.ha * x[self.hi] - self.hb * y[self.hi], 0.0); E += np.sum(cv ** 2)
        np.add.at(gx, self.hi, -2 * cv * self.ha); np.add.at(gy, self.hi, -2 * cv * self.hb)
        return E, np.concatenate([gx, gy, gt])

def inflate(P, z, t0=0.75, tol=1e-13):
    t = t0; step = 0.02; best = None
    while step > 2e-5 and t < 1.2:
        r = minimize(P.energy, z, args=(t,), jac=True, method='L-BFGS-B', options={'maxiter': 3000, 'ftol': 1e-16, 'gtol': 1e-10})
        if r.fun < tol: best = (t, r.x.copy()); z = r.x; t += step
        else:
            if best is None: return (0, None)
            t = best[0]; z = best[1]; step /= 2; t += step
    return best

def solve(Ls, cells, starts=20, seed=0):
    n = len(cells); L, hps, cen = setup(Ls, cells); P = Prob(L, hps, n); rng = np.random.default_rng(seed); best = (0, None)
    for s in range(starts):
        z = np.concatenate([cen[:, 0] + rng.uniform(-.25, .25, n), cen[:, 1] + rng.uniform(-.25, .25, n), rng.uniform(0, math.pi / 2, n)])
        b = inflate(P, z)
        if b and b[0] > best[0]: best = b
    return best

def job(a):
    Ls, m, seed, starts = a; return m, solve(Ls, cells_of(m), starts, seed)

if __name__ == '__main__':
    from multiprocessing import Pool
    if sys.argv[1] == 'gradcheck':
        L, hps, cen = setup('4.88', cells_of(29011711)); P = Prob(L, hps, 19); rng = np.random.default_rng(1)
        z = np.concatenate([cen[:, 0] + rng.uniform(-.3, .3, 19), cen[:, 1] + rng.uniform(-.3, .3, 19), rng.uniform(0, 2, 19)]); E, g = P.energy(z, 1.0)
        num = np.array([(P.energy(z + 1e-6 * np.eye(57)[i], 1.0)[0] - P.energy(z - 1e-6 * np.eye(57)[i], 1.0)[0]) / 2e-6 for i in range(57)])
        print('E', E, 'max grad err', np.abs(g - num).max(), 'grad norm', np.abs(g).max()); sys.exit()
    Ls = sys.argv[1]; masks = [int(t) for t in sys.argv[2].split(',')]; starts = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    with Pool(9) as p:
        res = p.map(job, [(Ls, m, s, starts) for m in masks for s in range(9)], chunksize=1)
    for m in masks:
        t, z = max((r[1] for r in res if r[0] == m), key=lambda r: r[0])
        print(f'{m:9d} {show(m)}  t_max ~ {t:.6f}')
        if z is not None and os.environ.get('DUMP'):
            n = 19; cs = cells_of(m)
            for i in range(n): print(f'    cell {cs[i]:2d}  x={z[i]:.4f} y={z[n+i]:.4f} ang={math.degrees(z[2*n+i]) % 90:6.2f}')
