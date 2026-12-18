"""Numerical exploration of the local endgame (NOT rigorous).
For fixed angles of the nine 'rigid' squares of Wainwright's packing, the contact/wall constraints are
linear in the centres and L, so min L is an LP.  We check V(theta) >= L* near theta* and look at margins."""
import sys, math, itertools, numpy as np
from scipy.optimize import linprog
r2 = math.sqrt(2); LS = 3 + 4 * r2 / 3
W = {1: (.5, LS - .5, 0), 2: (1.5, LS - .5, 0), 4: (LS - .5, .5, 0), 5: (LS - 1.5, .5, 0), 7: (LS - .5, 1.5, 0), 8: (LS - 1.5, 1.5, 0), 10: (LS - .5, LS - .5, 0),
     11: (1.5 + 1.5 * r2, 2.5 + 2 * r2 / 3, 45), 13: (2 + 2 * r2 / 3, 2 + r2 / 2, 45), 14: (2 + r2 / 6, 2 + r2, 45)}
IDS = sorted(W); IX = {s: i for i, s in enumerate(IDS)}; N = len(IDS)
def h(phi): return 0.5 * (abs(math.cos(phi)) + abs(math.sin(phi)))
# contact list: (A, B, normal angle of B's edge in B's frame [deg, relative to B's angle], kind)
#   meaning: A lies beyond B's edge whose outward normal is at angle theta_B + rel
EDGE = [  # corner-on-edge contacts (unique separating edge)
    (2, 14, 90, 'P4'),     # 14's upper-left edge: normal at 45+90=135deg
    (10, 11, 0, 'Q2'),     # 11's upper-right edge: normal at 45deg
    (13, 8, 90, 'F3'),     # 8's top edge
    (14, 11, 180, 'X1'),   # 14's corner on 11's lower-left edge: normal at 225deg
]
PAIR = [  # edge-edge contacts: (A, B, rel angle of B's normal pointing to A), mode a = B's normal, mode b = A's normal (reversed)
    (2, 1, 0, 'P2'), (13, 14, -90, 'P5'), (11, 13, 0, 'Q1'), (8, 5, 90, 'F2'), (7, 8, 0, 'H1'), (4, 5, 0, 'H2'), (7, 4, 90, 'H3'),
]
WALL = [(1, 'L'), (1, 'T'), (2, 'T'), (4, 'R'), (4, 'B'), (5, 'B'), (7, 'R'), (10, 'R'), (10, 'T')]

def lp(theta, modes, rad=0.05, use=None, wall=None):
    """theta: dict id->angle(rad). modes: tuple of 0/1 per PAIR. returns min L."""
    nv = 2 * N + 1; A = []; b = []          # A z <= b
    def add_sep(Asq, Bsq, ang):
        n = (math.cos(ang), math.sin(ang)); s = 0.5 + h(ang - theta[Asq]); row = np.zeros(nv)
        row[2 * IX[Asq]] -= n[0]; row[2 * IX[Asq] + 1] -= n[1]; row[2 * IX[Bsq]] += n[0]; row[2 * IX[Bsq] + 1] += n[1]; A.append(row); b.append(-s)
    for (a, bb, rel, name) in EDGE:
        if use is not None and name not in use: continue
        add_sep(a, bb, theta[bb] + math.radians(rel))
    for k, (a, bb, rel, name) in enumerate(PAIR):
        if use is not None and name not in use: continue
        if modes[k] == 0: add_sep(a, bb, theta[bb] + math.radians(rel))
        else: add_sep(bb, a, theta[a] + math.radians(rel) + math.pi)
    for (s, w) in (WALL if wall is None else wall):
        row = np.zeros(nv); hh = h(theta[s])
        if w == 'L': row[2 * IX[s]] = -1; A.append(row); b.append(-hh)
        if w == 'B': row[2 * IX[s] + 1] = -1; A.append(row); b.append(-hh)
        if w == 'R': row[2 * IX[s]] = 1; row[-1] = -1; A.append(row); b.append(-hh)
        if w == 'T': row[2 * IX[s] + 1] = 1; row[-1] = -1; A.append(row); b.append(-hh)
    bounds = []
    for s in IDS: bounds += [(W[s][0] - rad, W[s][0] + rad), (W[s][1] - rad, W[s][1] + rad)]
    bounds.append((0, 10))
    c = np.zeros(nv); c[-1] = 1
    r = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=bounds, method='highs')
    return r.fun if r.status == 0 else (float('inf') if r.status == 2 else float('nan'))

def V(theta, **kw):
    return min(lp(theta, m, **kw) for m in itertools.product((0, 1), repeat=len(PAIR)))

if __name__ == '__main__':
    th0 = {s: math.radians(W[s][2]) for s in IDS}
    print('L*', LS, 'V(theta*) - L* =', V(th0) - LS)
    for rad in (0.01, 0.02, 0.05, 0.1):
        out = []
        for grp in ((8,), (5, 8), (4, 5, 7, 8), (11, 13, 14), (14,), (11,), (13,)):
            for d in (-0.5, 0.5):
                th = dict(th0)
                for q in grp: th[q] += math.radians(d)
                out.append(f'{grp}{d:+.1f}: {(V(th, rad=rad) - LS) / math.radians(abs(d)):+.4f}')
        print('rad', rad, ' slopes:', '  '.join(out))
    # worst direction search (random + coordinate refinement) at small scale
    rng = np.random.default_rng(1); eps = math.radians(0.2)
    for rad in (0.01, 0.02, 0.05):
        best = (1e9, None)
        for t in range(400):
            d = rng.choice([-1, 0, 1], size=N) * rng.uniform(0.3, 1, size=N)
            if not d.any(): continue
            d = d / np.abs(d).max(); th = {q: th0[q] + eps * d[IX[q]] for q in IDS}
            v = (V(th, rad=rad) - LS) / eps
            if v < best[0]: best = (v, d)
        print('rad', rad, 'worst slope found', round(best[0], 5), 'direction', {q: round(float(best[1][IX[q]]), 2) for q in IDS})
