"""Build solver instances: marks in the frame [0,U]^2, a concentric container of side L,
and the nearest-mark class of Wainwright's packing (or a given omitted pair)."""
import sys, math, json
import numpy as np
sys.path.insert(0, 'explore')
from marks_opt import marks_from
S2 = math.sqrt(2)
U = 4.886
PARAMS = [1.5707245963761518, 0.4990957334029866, 0.7059609011416091, 0.9227533582935745, 1.4944322156699612]
STRUCT = ['g', 'm', 'd', 'd']

def w19():
    d = json.load(open('data/wainwright19.json'))
    from fractions import Fraction as Fr
    out = []
    for s in d['squares']:
        x = float(Fr(s['x'][0])) + float(Fr(s['x'][1]))*S2
        y = float(Fr(s['y'][0])) + float(Fr(s['y'][1]))*S2
        out.append((s['id'], x, y, math.radians(s['deg'])))
    return out

def ownnorm(mx, my, cx, cy, th):
    c, s = math.cos(th), math.sin(th); dx, dy = mx - cx, my - cy
    return max(abs(c*dx + s*dy), abs(-s*dx + c*dy))

if __name__ == '__main__':
    L = float(sys.argv[1]); out = sys.argv[2]
    omit = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else None
    M = marks_from(np.array(PARAMS), U, STRUCT)
    LS = 3 + 4*S2/3; sh = (U - LS)/2
    assign = {}
    for (i, x, y, th) in w19():
        ds = sorted((ownnorm(mx, my, x + sh, y + sh, th), k) for k, (mx, my) in enumerate(M))
        assign[i] = ds[0][1]
        print(f"sq {i:2d} -> mark {ds[0][1]:2d} d={ds[0][0]:.4f}  next {ds[1][1]:2d} d={ds[1][0]:.4f}")
    used = sorted(assign.values()); assert len(set(used)) == 19
    w_omit = [k for k in range(21) if k not in used]
    print('Wainwright class omits marks', w_omit, [tuple(np.round(M[k], 3)) for k in w_omit])
    if omit is None: omit = w_omit
    lo = (U - L)/2; hi = U - lo
    with open(out, 'w') as f:
        f.write(f"{lo!r} {hi!r} 0.9990 21\n")
        for k, (mx, my) in enumerate(M): f.write(f"{float(mx)!r} {float(my)!r} {0 if k in omit else 1}\n")
    print('wrote', out, 'omit', omit, 'L', L)
