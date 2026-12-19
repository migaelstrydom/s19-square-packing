"""The 25 cells (exact, fixed-point units 2^-32) and the instance writer for the engine.

Container [0,Lc]^2 with Lc = LG / 2^32.  Cell index = row*5 + col, row 0 = bottom.
  corners   : squares [1/2, C]^2 and their images, C = 1/2 + 0.849
  bands     : 3 cells per wall band (depth B0 - 1/2); the two outer ones are pentagons that take half of the
              little square [C,B0]^2 each (split along the diagonal)
  interior  : 3x3 block of S x S squares, S = 0.707 (2 S^2 < 1, so the diameter is < 1)
All four bands are images of the bottom band under the symmetries of the square."""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import math
from fractions import Fraction as Fr
G = 32; ONE = 1 << G; HALF = 1 << (G - 1)
S_FIX = (707 * ONE) // 1000
C_OFF = (849 * ONE) // 1000
assert 2 * S_FIX * S_FIX < ONE * ONE          # interior cells have diameter < 1

def r2_up(bits=200):
    n = 2 << (2 * bits); return Fr(math.isqrt(n) + 1, 1 << bits)          # > sqrt(2)
def LG_star():
    x = (3 + Fr(4, 3) * r2_up()) * ONE; return -((-x.numerator) // x.denominator)      # ceil(2^32 (3 + 4 sqrt2/3)) or more
def LG_of(Lstr):
    if Lstr == 'star': lg = LG_star()
    else:
        x = Fr(Lstr) * ONE; lg = -((-x.numerator) // x.denominator)
    if (lg - 3 * S_FIX) % 2: lg += 1          # make the layout exactly symmetric
    return lg

class Layout:
    def __init__(self, LG):
        self.LG = LG; inner = LG - 2 * HALF - 3 * S_FIX; assert inner % 2 == 0
        self.B0 = HALF + inner // 2; self.B1 = self.B0 + 3 * S_FIX; assert self.B1 == LG - self.B0
        self.C = HALF + C_OFF; assert self.C < self.B0
        tot = LG - 2 * self.C; self.w1 = tot // 3; self.w2 = tot - 2 * self.w1
        self.cells = self._build()
    def _rot(self, hps):       # (x,y) -> (LG - y, x)
        return [(-b, a, q - b * self.LG) for (a, b, q) in hps]
    def _mir(self, hps):       # (x,y) -> (LG - x, y); reverses orientation
        return [(-a, b, q - a * self.LG) for (a, b, q) in reversed(hps)]
    def _build(self):
        LG, B0, C, w1, w2, S = self.LG, self.B0, self.C, self.w1, self.w2, S_FIX
        def rect(x0, x1, y0, y1): return [(0, -1, -y0), (1, 0, x1), (0, 1, y1), (-1, 0, -x0)]
        cells = {}
        corner = rect(HALF, C, HALF, C)
        band1 = [(0, -1, -HALF), (1, 0, C + w1), (0, 1, B0), (-1, 1, 0), (-1, 0, -C)]
        band2 = rect(C + w1, C + w1 + w2, HALF, B0)
        band3 = self._mir(band1)
        bottom = [corner, band1, band2, band3]
        ring = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (4, 3), (4, 2), (4, 1), (4, 0), (3, 0), (2, 0), (1, 0)]
        cur = bottom
        for side in range(4):
            for t in range(4):
                r, c = ring[side * 4 + t]; cells[r * 5 + c] = cur[t]
            cur = [self._rot(h) for h in cur]
        for r in range(3):
            for c in range(3):
                cells[(r + 1) * 5 + (c + 1)] = rect(B0 + c * S, B0 + (c + 1) * S, B0 + r * S, B0 + (r + 1) * S)
        return cells
    def verts(self, cell):
        h = self.cells[cell]; out = []
        for i in range(len(h)):
            (a1, b1, q1), (a2, b2, q2) = h[i - 1], h[i]; d = a1 * b2 - a2 * b1; assert d > 0
            out.append((Fr(q1 * b2 - q2 * b1, d), Fr(a1 * q2 - a2 * q1, d)))
        return out
    def write(self, path, cells):
        with open(path, 'w') as f:
            f.write(f"{self.LG} {len(cells)}\n")
            for c in cells:
                h = self.cells[c]; f.write(f"1\n{len(h)}\n" + ''.join(f"{a} {b} {q}\n" for (a, b, q) in h))
    def check_tiling(self):
        """exact: every cell is a convex polygon inside the centre box, the cells are pairwise interior-disjoint
        (some edge line of one of the two separates them) and their areas add up to the area of the box.
        Hence the (closed) cells cover the centre box [1/2, Lc-1/2]^2."""
        LG = self.LG; V = {c: self.verts(c) for c in range(25)}; area = Fr(0)
        for c in range(25):
            v = V[c]; n = len(v)
            assert all(HALF <= x <= LG - HALF and HALF <= y <= LG - HALF for x, y in v)
            for i in range(n):          # strictly convex, counter-clockwise, and each vertex satisfies all half-planes
                (x0, y0), (x1, y1), (x2, y2) = v[i], v[(i + 1) % n], v[(i + 2) % n]
                assert (x1 - x0) * (y2 - y1) - (y1 - y0) * (x2 - x1) > 0
            assert all(a * x + b * y <= q for (a, b, q) in self.cells[c] for x, y in v)
            area += sum(v[i][0] * v[(i + 1) % n][1] - v[(i + 1) % n][0] * v[i][1] for i in range(n)) / 2
        for c in range(25):
            for d in range(c + 1, 25):
                sep = any(all(a * x + b * y >= q for x, y in V[o]) for (h, o) in ((self.cells[c], d), (self.cells[d], c)) for (a, b, q) in h)
                assert sep, (c, d)
        assert area == (LG - ONE) ** 2
        return True

def sym_maps():
    maps = []
    for rot in range(4):
        for fl in (0, 1):
            m = []
            for c in range(25):
                r, k = divmod(c, 5)
                if fl: k = 4 - k
                for _ in range(rot): r, k = k, 4 - r
                m.append(r * 5 + k)
            maps.append(m)
    return maps
MAPS = sym_maps()
def canon(mask):
    best = None
    for m in MAPS:
        t = 0
        for c in range(25):
            if mask >> c & 1: t |= 1 << m[c]
        if best is None or t < best: best = t
    return best
def cells_of(mask): return [c for c in range(25) if mask >> c & 1]
def show(mask): return '/'.join(''.join('#' if mask >> (r * 5 + c) & 1 else '.' for c in range(5)) for r in reversed(range(5)))

def check_symmetry(lay):
    """exact: the eight cell permutations MAPS are induced by the eight symmetries of the container"""
    LG = lay.LG; k = 0
    for rot in range(4):
        for fl in (0, 1):
            def f(x, y):
                if fl: x = LG - x
                for _ in range(rot): x, y = LG - y, x
                return (x, y)
            m = MAPS[k]; k += 1
            for c in range(25):
                assert set(f(x, y) for x, y in lay.verts(c)) == set(lay.verts(m[c])), (c, m[c])
    return True

if __name__ == '__main__':
    lay = Layout(LG_of('star'))
    print('LG', lay.LG, 'Lc', lay.LG / ONE, 'tiling', lay.check_tiling(), 'symmetry', check_symmetry(lay))
    print('B0', lay.B0 / ONE, 'C', lay.C / ONE, 'w1', lay.w1 / ONE, 'w2', lay.w2 / ONE, 'S', S_FIX / ONE)
