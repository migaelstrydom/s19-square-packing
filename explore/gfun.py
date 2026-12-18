"""Float prototype of the endgame function G (see notes in the write-up).
Angles (radians, deviations from Wainwright): a=sq1, b=sq2, e=sq5, g=sq8, t=sq10, al=sq13 (cluster),
u = sq14 - sq13, v = sq11 - sq13.  Leaf constants: lateral bounds T12, T5, T1, T58 and x-ranges of sq5, sq8.
G >= 0 for all angles in the leaf  ==>  L >= L*."""
import math, itertools, random
r2 = math.sqrt(2); LS = 3 + 4 * r2 / 3
def G(a, b, e, g, t, al, u, v, C, parts=False):
    T12, T5, T1, T58, x5lo, x5hi, x8lo, x8hi = C
    s, c = math.sin, math.cos
    psi = math.pi / 4 + al + u; om = math.pi / 4 + al + v
    K12 = 0.5 + 0.5 * (c(b - a) + abs(s(b - a)))
    S12 = min(c(a) * K12 - abs(s(a)) * T12, c(b) * K12 - abs(s(b)) * T12)
    X2 = 0.5 * (c(a) + abs(s(a))) + S12
    S5 = c(u) * (1 + c(u)) / 2 + abs(s(u)) * (c(u) / 2 - T5)
    P0 = s(psi) * X2 + c(psi) * 0.5 * (c(b) + abs(s(b))) + 0.5 + c(al + u - b) / r2 + S5
    S1 = c(v) * (1 + c(v)) / 2 + abs(s(v)) * (c(v) / 2 - T1)
    Ht = 0.5 * (c(t) + abs(s(t))); Q0 = 0.5 + c(al + v - t) / r2 + S1
    K58 = 0.5 + 0.5 * (c(g - e) + abs(s(g - e))); He = 0.5 * (c(e) + abs(s(e)))
    F3 = 0.5 + c(g - al) / r2
    Fi = -max(s(g) * x5lo, s(g) * x5hi) + c(g) * He + K58 + F3                       # 8's bottom edge separates 8 from 5
    Fii = -max(s(g) * x8lo, s(g) * x8hi) + c(g) * (He + c(e) * K58 - abs(s(e)) * T58) + F3   # 5's top edge separates
    Fv = min(Fi, Fii)
    cP = s(math.pi / 4 + g - al - v); cF = c(v - u); cQ = s(3 * math.pi / 4 + g - al - u)
    M = cP * c(psi) + cQ * (c(om) + s(om))
    N = cP * P0 + cF * Fv + cQ * ((c(om) + s(om)) * Ht + Q0)
    Gv = N - LS * M
    # the three half-planes meet c13: p.c >= Pv, n.c >= Fv, q.c <= Qv with p=(sin psi,-cos psi), n=(-sin g,cos g), q=(cos om, sin om)
    return (Gv, N / M, M) if parts else Gv

C_NOM = (0.0, 0.0, 0.0, 0.0, LS - 1.5, LS - 1.5, LS - 1.5, LS - 1.5)
if __name__ == '__main__':
    print('G(0) =', G(0, 0, 0, 0, 0, 0, 0, 0, C_NOM), ' N/M =', G(0, 0, 0, 0, 0, 0, 0, 0, C_NOM, True)[1], 'L*', LS)
    for d in (0.5, 1, 2, 5, 10):
        al = math.radians(d); Gv, D, M = G(0, 0, 0, 0, 0, al, 0, 0, C_NOM, True); cc = math.cos(al)
        print(f'  cluster {d:4.1f} deg: N/M - L* = {D - LS:.3e}   closed form {(4 * r2 * cc + 6 * cc * cc + 3) / (1 + 2 * cc * cc) - LS:.3e}  G={Gv:.3e}')
    # compare with LP (positions free within small boxes): dual bound <= LP value
    import sys; sys.path.insert(0, 'explore'); import endgame_lp as E
    rng = random.Random(1); th0 = {q: math.radians(E.W[q][2]) for q in E.IDS}
    C = (0.06, 0.06, 0.06, 0.06, LS - 1.5 - 0.03, LS - 1.5, LS - 1.5 - 0.03, LS - 1.5)
    worst = 1e9; mism = 0
    for it in range(300):
        sc = math.radians(rng.choice([0.05, 0.2, 0.5, 1.0]))
        a, b, e, g, t, u, v = [sc * rng.uniform(-1, 1) for _ in range(7)]; al = math.radians(rng.uniform(-2, 2))
        Gv, D, M = G(a, b, e, g, t, al, u, v, C, True)
        th = dict(th0); th[1] += a; th[2] += b; th[5] += e; th[8] += g; th[10] += t; th[13] += al; th[14] += al + u; th[11] += al + v
        Vlp = E.V(th, rad=0.03)
        worst = min(worst, Gv); mism += (D > Vlp + 1e-9)
        if it < 6: print(f'  sample: G={Gv:+.3e}  bound-L*={D - LS:+.3e}  LP-L*={Vlp - LS:+.3e}')
    print('min G over samples', worst, ' samples where dual bound exceeds LP value (should be 0):', mism)
