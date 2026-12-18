"""Wainwright's 19-square packing: load witness, fit exact Q(sqrt2) coordinates, list contacts."""
import re, math, json, sys
from fractions import Fraction as Fr
import numpy as np

S2 = math.sqrt(2.0)
LSTAR = 3 + 4*S2/3

def load(path):
    txt = open(path).read()
    sq = []
    for m in re.finditer(r"- id: (\d+)\s+center:\s+- '([^']+)'\s+- '([^']+)'\s+angle: '([^']+)'", txt):
        sq.append((int(m.group(1)), float(m.group(2)), float(m.group(3)), float(m.group(4))))
    return sq

def fit(x, maxden=12):
    """x ~ p + q*sqrt2 with small rationals."""
    best = None
    for dq in range(1, maxden+1):
        for nq in range(-6*dq, 6*dq+1):
            q = Fr(nq, dq)
            r = x - float(q)*S2
            p = Fr(r).limit_denominator(maxden)
            err = abs(float(p) + float(q)*S2 - x)
            if err < 1e-12:
                cand = (p.denominator + q.denominator + abs(p.numerator) + abs(q.numerator), p, q)
                if best is None or cand[0] < best[0]:
                    best = cand
    return best[1], best[2]

def corners(cx, cy, deg):
    t = math.radians(deg); c, s = math.cos(t), math.sin(t)
    return [(cx + (a*c - b*s)/2, cy + (a*s + b*c)/2) for a, b in ((1,1),(-1,1),(-1,-1),(1,-1))]

def sat_gap(A, B):
    """max over 8 edge normals of separation gap (>=0 means disjoint interiors)."""
    best = -1e9
    for (cx, cy, deg) in (A, B):
        t = math.radians(deg)
        for k in range(4):
            n = (math.cos(t + k*math.pi/2), math.sin(t + k*math.pi/2))
            pa = [n[0]*x + n[1]*y for x, y in corners(*A)]
            pb = [n[0]*x + n[1]*y for x, y in corners(*B)]
            best = max(best, min(pb) - max(pa))
    return best

if __name__ == '__main__':
    sq = load(sys.argv[1])
    out = []
    for (i, x, y, a) in sq:
        px, qx = fit(x); py, qy = fit(y)
        out.append(dict(id=i, x=[str(px), str(qx)], y=[str(py), str(qy)], deg=int(a)))
        print(f"{i:2d}  x={x:.6f} = {px} + {qx}*r2   y={y:.6f} = {py} + {qy}*r2   {a:.0f}deg")
    json.dump(dict(side=['3', '4/3'], squares=out), open('data/wainwright19.json', 'w'), indent=1)
    P = {i: (x, y, a) for i, x, y, a in sq}
    print('pair contacts (gap<1e-9):')
    for i in P:
        for j in P:
            if i < j:
                g = sat_gap(P[i], P[j])
                if g < 1e-9: print(f"  {i}-{j}  gap={g:.2e}")
                elif g < 0.06: print(f"     near {i}-{j}  gap={g:.5f}")
    print('wall contacts:')
    for i, (x, y, a) in P.items():
        cs = corners(x, y, a)
        xs = [c[0] for c in cs]; ys = [c[1] for c in cs]
        w = []
        for name, g in (('L', min(xs)), ('R', LSTAR-max(xs)), ('B', min(ys)), ('T', LSTAR-max(ys))):
            if g < 1e-9: w.append(name)
            elif g < 0.06: w.append(f"{name}~{g:.4f}")
        if w: print(f"  {i}: {' '.join(w)}")
