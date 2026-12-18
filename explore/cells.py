"""5x5 capacity-one cell grid on the centre box of [0,L]^2, masks and instances."""
import sys, math, json, itertools
from fractions import Fraction as Fr
S2 = math.sqrt(2); LSTAR = 3 + 4*S2/3
S_IN = 0.704

def bounds(L, s_in=S_IN):
    a = (L - 1 - 3*s_in)/2
    return [0.5, 0.5 + a, 0.5 + a + s_in, 0.5 + a + 2*s_in, 0.5 + a + 3*s_in, L - 0.5]

def cell_of(x, y, L):
    b = bounds(L)
    def idx(t):
        for k in range(5):
            if t < b[k+1] - 1e-9 or k == 4: return k
    return idx(y)*5 + idx(x)       # cell id = row*5 + col, row 0 = bottom

def w19():
    d = json.load(open('data/wainwright19.json')); out = []
    for s in d['squares']:
        x = float(Fr(s['x'][0])) + float(Fr(s['x'][1]))*S2
        y = float(Fr(s['y'][0])) + float(Fr(s['y'][1]))*S2
        out.append((s['id'], x, y, s['deg']))
    return out

def wmask():
    cells = {}
    for (i, x, y, d) in w19(): cells[i] = cell_of(x, y, LSTAR)
    assert len(set(cells.values())) == 19, cells
    return cells

def write_instance(path, L, cells, s_in=S_IN):
    b = bounds(L, s_in)
    with open(path, 'w') as f:
        f.write(f"0.0 {L!r} {len(cells)}\n")
        for c in cells:
            r, k = divmod(c, 5); x0, x1, y0, y1 = b[k], b[k+1], b[r], b[r+1]
            f.write(f"4 {x0!r} {y0!r} {x1!r} {y0!r} {x1!r} {y1!r} {x0!r} {y1!r}\n")

if __name__ == '__main__':
    L = float(sys.argv[1]); out = sys.argv[2]
    if len(sys.argv) > 3: cells = [int(t) for t in sys.argv[3].split(',')]
    else:
        wm = wmask(); cells = sorted(wm.values())
        print('W cells by square:', wm)
        grid = [['#' if r*5+c in cells else '.' for c in range(5)] for r in range(5)]
        print('\n'.join(''.join(row) for row in reversed(grid)))
    write_instance(out, L, cells)
