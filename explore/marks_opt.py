"""Optimise a D4-symmetric 21-mark set so that every unit square inside [0,L]^2 has a mark
within own-frame max-norm distance < 1/2 of its centre.  Numerical exploration only."""
import sys, math, numpy as np
from scipy.optimize import minimize

def marks_from(params, L, struct):
    """struct: list of orbit kinds 'g' (2 params), 'm' (1), 'd' (1); centre always included."""
    h = L/2; pts = [(0.0, 0.0)]; k = 0
    for s in struct:
        if s == 'g':
            p, q = params[k], params[k+1]; k += 2
            for a, b in ((p, q), (q, p)):
                for sa in (1, -1):
                    for sb in (1, -1): pts.append((sa*a, sb*b))
        elif s == 'm':
            t = params[k]; k += 1
            pts += [(t, 0), (-t, 0), (0, t), (0, -t)]
        elif s == 'd':
            t = params[k]; k += 1
            pts += [(t, t), (-t, t), (t, -t), (-t, -t)]
    return np.array(pts) + h

def rho(M, L, nth=46, ng=161, refine=True):
    """max over poses of min own-norm distance to a mark (theta in [0, pi/4] by symmetry)."""
    worst = (0.0, None)
    for th in np.linspace(0, math.pi/4, nth):
        c, s = math.cos(th), math.sin(th); h = (c + s)/2
        g = np.linspace(h, L - h, ng)
        X, Y = np.meshgrid(g, g, indexing='ij')
        D = np.full(X.shape, np.inf)
        for mx, my in M:
            dx = X - mx; dy = Y - my
            d = np.maximum(np.abs(c*dx + s*dy), np.abs(-s*dx + c*dy))
            np.minimum(D, d, out=D)
        i = np.unravel_index(np.argmax(D), D.shape)
        v = D[i]
        if refine:
            # local refinement around the worst grid point
            cx, cy = X[i], Y[i]; step = (L - 2*h)/(ng - 1)
            for _ in range(3):
                gx = np.clip(np.linspace(cx - step, cx + step, 21), h, L - h)
                gy = np.clip(np.linspace(cy - step, cy + step, 21), h, L - h)
                XX, YY = np.meshgrid(gx, gy, indexing='ij')
                DD = np.full(XX.shape, np.inf)
                for mx, my in M:
                    dx = XX - mx; dy = YY - my
                    np.minimum(DD, np.maximum(np.abs(c*dx + s*dy), np.abs(-s*dx + c*dy)), out=DD)
                j = np.unravel_index(np.argmax(DD), DD.shape)
                v = max(v, DD[j]); cx, cy = XX[j], YY[j]; step /= 10
        if v > worst[0]: worst = (v, (th, cx if refine else X[i], cy if refine else Y[i]))
    return worst

if __name__ == '__main__':
    L = float(sys.argv[1]) if len(sys.argv) > 1 else 4.886
    struct = ['g', 'm', 'd', 'd']
    h0 = 4.8229/2
    x0 = np.array([0.641, 0.203, 0.284, 0.383, 0.610])*h0   # Mira Cult's layout, scaled
    for Ltest in (4.8229, 4.86, 4.886):
        print('mira layout at', Ltest, rho(marks_from(np.array([0.641, 0.203, 0.284, 0.383, 0.610])*Ltest/2, Ltest, struct), Ltest))
    f = lambda p: rho(marks_from(p, L, struct), L, nth=24, ng=81)[0]
    best = None
    rng = np.random.default_rng(1)
    for trial in range(6):
        start = x0*(1 + (0.06*rng.standard_normal(5) if trial else 0))
        r = minimize(f, start, method='Nelder-Mead', options=dict(xatol=1e-4, fatol=1e-5, maxiter=700))
        val = rho(marks_from(r.x, L, struct), L)
        print(trial, np.round(r.x, 4), 'coarse', round(r.fun, 5), 'fine', round(val[0], 5), val[1])
        if best is None or val[0] < best[0]: best = (val[0], r.x)
    print('BEST', best[0], list(best[1]))
