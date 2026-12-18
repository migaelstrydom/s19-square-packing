"""Exact 25-cell layout (fixed-point units 2^-32) and instance writer for sqx.

Cells (index = row*5 + col, row 0 = bottom):
  corners   : squares [1/2, C]^2 and images
  bands     : 3 cells per wall band (depth B0 - 1/2); the two outer ones are pentagons that
              take half of the little square [C,B0]^2 each (split along the diagonal)
  interior  : 3x3 block of S x S squares, 2 S^2 < 1 (diameter < 1)
All four bands are images of the bottom band under the symmetries of the square."""
import sys, math
from fractions import Fraction as Fr
G = 32; ONE = 1 << G; HALF = 1 << (G - 1)
S_FIX = (707 * ONE) // 1000            # interior side 0.707 (rounded down); 2*S^2 < 2^64
C_OFF = (849 * ONE) // 1000            # corner cell side 0.849
assert 2 * S_FIX * S_FIX < ONE * ONE

def r2_up(bits=200):
    n = 2 << (2 * bits); return Fr(math.isqrt(n) + 1, 1 << bits)
def LG_star():
    x = (3 + Fr(4, 3) * r2_up()) * ONE; lg = -((-x.numerator) // x.denominator)
    return lg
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
        bottom = [corner, band1, band2, band3]            # cols 0..3 of row 0 (col 4 = corner image)
        # ring positions in CCW order starting at (row0,col0): bottom row cols 0..3, right col rows 0..3, top row cols 4..1, left col rows 4..1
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
            (a1, b1, q1), (a2, b2, q2) = h[i - 1], h[i]; d = a1 * b2 - a2 * b1
            out.append((Fr(q1 * b2 - q2 * b1, d), Fr(a1 * q2 - a2 * q1, d)))
        return out
    def contains(self, cell, x, y, eps=0):
        return all(a * x + b * y <= q + eps for (a, b, q) in self.cells[cell])
    def write(self, path, cells):
        with open(path, 'w') as f:
            f.write(f"{self.LG} {len(cells)}\n")
            for c in cells:
                h = self.cells[c]; f.write(f"1\n{len(h)}\n" + ''.join(f"{a} {b} {q}\n" for (a, b, q) in h))

def wmask(lay):
    """cells of Wainwright's packing (centres scaled to fixed units, floats)"""
    sys.path.insert(0, 'explore'); from cells import w19
    out = {}
    for (i, x, y, d) in w19():
        X, Y = x * ONE, y * ONE
        cand = [c for c in range(25) if lay.contains(c, X, Y, eps=1e-3 * ONE * 0 + 4096)]
        out[i] = cand
    return out

if __name__ == '__main__':
    lay = Layout(LG_of(sys.argv[1])); out = sys.argv[2]
    # sanity: areas tile the centre box
    area = Fr(0)
    for c in range(25):
        v = lay.verts(c); area += sum(v[i][0] * v[(i + 1) % len(v)][1] - v[(i + 1) % len(v)][0] * v[i][1] for i in range(len(v))) / 2
    assert area == (lay.LG - ONE) ** 2, (area, (lay.LG - ONE) ** 2)
    if len(sys.argv) > 3: cells = [int(t) for t in sys.argv[3].split(',')]
    else:
        wm = wmask(Layout(LG_of('star'))); print('W candidates:', {k: v for k, v in wm.items() if len(v) != 1}); cells = sorted(v[0] for v in wm.values())
        print('W mask cells', cells)
    lay.write(out, cells)
    print('LG', lay.LG, lay.LG / ONE, 'B0', lay.B0 / ONE, 'C', lay.C / ONE, 'w1', lay.w1 / ONE, 'w2', lay.w2 / ONE)
