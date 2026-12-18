"""Exact (fixed-point, 2^-32) instances for sqx: cell grid on the centre box of [0,L]^2."""
import sys, math
from fractions import Fraction as Fr
G = 32
def r2_up(bits=200):
    """rational upper bound for sqrt(2)"""
    n = 2 << (2*bits); x = math.isqrt(n) + 1
    return Fr(x, 1 << bits)
def Lstar_up():
    return 3 + Fr(4, 3)*r2_up()
def fix_up(x): 
    x = Fr(x)*(1 << G); return -((-x.numerator)//x.denominator)
def grid(LGfix, s_in=Fr(704, 1000)):
    """cell boundaries in fixed units, symmetric about the centre: 0.5, 0.5+a, +s, +s, +s, L-0.5"""
    half = 1 << (G-1); s = fix_up(s_in)            # interior side rounded UP by <1 unit (still diameter < 1)
    inner = LGfix - 2*half - 3*s
    a_lo = inner//2; a_hi = inner - a_lo
    return [half, half + a_lo, half + a_lo + s, half + a_lo + 2*s, half + a_lo + 3*s, LGfix - half]
def write(path, LGfix, cells, s_in=Fr(704, 1000)):
    b = grid(LGfix, s_in)
    with open(path, 'w') as f:
        f.write(f"{LGfix} {len(cells)}\n")
        for c in cells:
            r, k = divmod(c, 5); f.write(f"{b[k]} {b[k+1]} {b[r]} {b[r+1]}\n")
if __name__ == '__main__':
    Larg = sys.argv[1]; out = sys.argv[2]
    LGfix = fix_up(Lstar_up()) if Larg == 'star' else fix_up(Fr(Larg))
    sys.path.insert(0, 'explore'); from cells import wmask
    cells = [int(t) for t in sys.argv[3].split(',')] if len(sys.argv) > 3 else sorted(wmask().values())
    write(out, LGfix, cells); print('LG', LGfix, LGfix/2**G, 'grid', [round(x/2**G, 6) for x in grid(LGfix)])
