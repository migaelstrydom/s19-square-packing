"""Upper bound s(19) <= 3 + 4 sqrt(2)/3: exact verification of Wainwright's packing in Q(sqrt 2).

Every coordinate is p + q*sqrt(2) with rational p, q; all comparisons are exact."""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import json, sys, os
from fractions import Fraction as Fr

class Q2:
    """p + q sqrt(2), p, q rational"""
    __slots__ = ('p', 'q')
    def __init__(s, p, q=0): s.p = Fr(p); s.q = Fr(q)
    def __add__(s, o): o = Q2.of(o); return Q2(s.p + o.p, s.q + o.q)
    def __sub__(s, o): o = Q2.of(o); return Q2(s.p - o.p, s.q - o.q)
    def __neg__(s): return Q2(-s.p, -s.q)
    def __mul__(s, o): o = Q2.of(o); return Q2(s.p * o.p + 2 * s.q * o.q, s.p * o.q + s.q * o.p)
    @staticmethod
    def of(x): return x if isinstance(x, Q2) else Q2(x)
    def sign(s):
        p, q = s.p, s.q
        if p >= 0 and q >= 0: return 1 if (p > 0 or q > 0) else 0
        if p <= 0 and q <= 0: return -1
        d = p * p - 2 * q * q                    # signs differ: compare |p| with |q| sqrt2
        return (1 if d > 0 else -1 if d < 0 else 0) * (1 if p > 0 else -1)
    def __le__(s, o): return (s - o).sign() <= 0
    def __ge__(s, o): return (s - o).sign() >= 0

def main(path):
    d = json.load(open(path)); L = Q2(d['side'][0], d['side'][1]); half = Fr(1, 2); hr = Q2(0, half)   # sqrt2/2
    assert (L - (Q2(3) + Q2(0, Fr(4, 3)))).sign() == 0
    sq = {}
    for s in d['squares']:
        cx = Q2(*s['x']); cy = Q2(*s['y'])
        if s['deg'] == 0: cs = [(cx + a, cy + b) for a, b in ((half, half), (-half, half), (-half, -half), (half, -half))]
        elif s['deg'] == 45: cs = [(cx + hr, cy), (cx, cy + hr), (cx - hr, cy), (cx, cy - hr)]      # unit square rotated 45deg: half-diagonal sqrt2/2
        else: raise ValueError
        sq[s['id']] = cs
    assert len(sq) == 19
    zero = Q2(0)
    for i, cs in sq.items():
        assert all(x >= zero and x <= L and y >= zero and y <= L for x, y in cs), f'square {i} not inside'
    axes = [(1, 0), (0, 1), (1, 1), (1, -1)]      # edge normals of both orientations (unnormalised)
    def lt_all(P, Qs):                              # max P <= min Q
        return all(a <= b for a in P for b in Qs)
    ids = sorted(sq); touching = 0
    for a in range(19):
        for b in range(a + 1, 19):
            A, B = sq[ids[a]], sq[ids[b]]; ok = False
            for (nx, ny) in axes:
                pa = [x * nx + y * ny for x, y in A]; pb = [x * nx + y * ny for x, y in B]
                if lt_all(pa, pb) or lt_all(pb, pa): ok = True; break
            assert ok, f'squares {ids[a]} and {ids[b]} overlap'
    print('Wainwright packing verified exactly: 19 unit squares, pairwise interior-disjoint, inside the square of side 3 + 4*sqrt(2)/3')
    return True

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'wainwright19.json'))
