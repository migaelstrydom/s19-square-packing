"""Rigorous local endgame test (interval arithmetic, mpmath.iv).  See PROOF.md, section 6.

INPUT   a leaf of the exact engine: for eight squares, playing the roles of squares 1,2,5,8,10,11,13,14 of
        Wainwright's packing, an outward octagon for the centre (bounds of x, y, x+y, x-y) and an angle window.
CLAIM   every packing of 19 unit squares in a square Q of side L, Q inside the engine's container [0,Lc]^2,
        whose eight squares lie in the leaf, has L >= L* = 3 + 4*sqrt(2)/3.

Angles: a,b,e,g,t = deviations of squares 1,2,5,8,10 from 0 (mod 90 deg); al = deviation of square 13 from
45 deg; u = th14 - th13, v = th11 - th13.  With o the lower left corner of Q, three contact chains give
    P:  p.(c13-o) >= P0 - cos(psi) L       p = (sin psi, -cos psi), psi = 45deg + al + u    (wall,1,2,14,13)
    F:  n.(c13-o) >= Fv                    n = (-sin g, cos g)                               (wall,5,8,13)
    Q:  q.(c13-o) <= (cos om + sin om)(L - Ht) - Q0     q = (cos om, sin om), om = 45deg + al + v   (13,11,10,walls)
and cP p + cF n - cQ q = 0 with cP = sin(45+g-al-v), cF = cos(v-u), cQ = sin(135+g-al-u) > 0, hence
    L * M >= N,   M = cP cos psi + cQ (cos om + sin om),   N = cP P0 + cF Fv + cQ ((cos om+sin om) Ht + Q0).
So it suffices that  G := N - L* M >= 0  on the leaf (and M > 0).  G = 0 at Wainwright's packing; G >= 0 is shown by
  (1) G(0,al) >= 0 on the face a=b=e=g=t=u=v=0 (closed form), and
  (2) G is nondecreasing along a path from the face to the point, moving one block of variables at a
      time radially: (e,g), (a,b), t, u, v; on each sector (fixed signs of the kink arguments) the
      directional derivatives along the sector's two rays are >= 0 (interval automatic differentiation
      with a mean value form).
Each chain inequality needs the separating edge of each contact to be one of the listed ones; that is
certified from the leaf's octagons (every other edge is shown unable to separate).
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys, math
from mpmath import iv, mp
iv.prec = 90
G32 = 1 << 32; MDIR = 1 << 22
I = iv.mpf
def ival(lo, hi): return iv.mpf([lo, hi])
PI = iv.pi; R2 = iv.sqrt(2); LS = 3 + 4 * R2 / 3
def iabs(x): return abs(x)

NV = 8; VARS = ('a', 'b', 'e', 'g', 't', 'al', 'u', 'v'); VIX = {k: i for i, k in enumerate(VARS)}
Z0 = I(0)
class D:
    """second-order jet with interval coefficients: value v, derivative d along one fixed direction (the 'ray'),
    gradient gv of v and gradient gd of d with respect to the 8 variables"""
    __slots__ = ('v', 'd', 'gv', 'gd')
    def __init__(s, v, d=0, gv=None, gd=None):
        s.v = I(v); s.d = I(d); s.gv = gv if gv is not None else [Z0] * NV; s.gd = gd if gd is not None else [Z0] * NV
    @staticmethod
    def var(name, val, ray):
        gv = [Z0] * NV; gv[VIX[name]] = I(1); return D(val, ray, gv, None)
    def __add__(s, o):
        if not isinstance(o, D): return D(s.v + o, s.d, s.gv, s.gd)
        return D(s.v + o.v, s.d + o.d, [x + y for x, y in zip(s.gv, o.gv)], [x + y for x, y in zip(s.gd, o.gd)])
    __radd__ = __add__
    def __neg__(s): return D(-s.v, -s.d, [-x for x in s.gv], [-x for x in s.gd])
    def __sub__(s, o):
        if not isinstance(o, D): return D(s.v - o, s.d, s.gv, s.gd)
        return D(s.v - o.v, s.d - o.d, [x - y for x, y in zip(s.gv, o.gv)], [x - y for x, y in zip(s.gd, o.gd)])
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, D): o = I(o); return D(s.v * o, s.d * o, [x * o for x in s.gv], [x * o for x in s.gd])
        return D(s.v * o.v, s.d * o.v + s.v * o.d, [x * o.v + s.v * y for x, y in zip(s.gv, o.gv)],
                 [gd1 * o.v + s.d * gv2 + gv1 * o.d + s.v * gd2 for gd1, gv1, gd2, gv2 in zip(s.gd, s.gv, o.gd, o.gv)])
    __rmul__ = __mul__
    def __truediv__(s, o): return s * (1 / I(o))            # division by constants only
def dsin(x):
    sn = iv.sin(x.v); cs = iv.cos(x.v)
    return D(sn, cs * x.d, [cs * q for q in x.gv], [cs * gd - sn * x.d * gv for gd, gv in zip(x.gd, x.gv)])
def dcos(x):
    sn = iv.sin(x.v); cs = iv.cos(x.v)
    return D(cs, -sn * x.d, [-sn * q for q in x.gv], [-sn * gd - cs * x.d * gv for gd, gv in zip(x.gd, x.gv)])
def dinv(x):
    v = 1 / x.v; v2 = v * v; v3 = v2 * v
    return D(v, -x.d * v2, [-q * v2 for q in x.gv], [-gd * v2 + 2 * x.d * gv * v3 for gd, gv in zip(x.gd, x.gv)])

class JetBackend:
    """interval jets (the rigorous evaluation used by check_G)"""
    sin = staticmethod(dsin); cos = staticmethod(dcos); inv = staticmethod(dinv); q = PI / 4; r2 = R2; ls = LS; half = 0.5

def Gfun(V, S, opt12, optF, C, K=JetBackend):
    """V: dict of values for a,b,e,g,t,al,u,v.  S: signs (+1/-1) of the kink arguments a,b,ba,e,ge,g,t,u,v.
    C: leaf constants.  K: arithmetic backend (interval jets by default; a symbolic one is used by zero_face_identity,
    so that the identity is proved for this very function).  Returns (G, M, quantities that must be positive)."""
    a, b, e, g, t, al, u, v = (V[k] for k in ('a', 'b', 'e', 'g', 't', 'al', 'u', 'v'))
    sin, cos, inv, q, half, r2 = K.sin, K.cos, K.inv, K.q, K.half, K.r2
    def abssin(x, sign): return sin(x) * sign                 # |sin x| with the sign of x resolved
    def lever(z, sign, xlo, xhi):                              # max(sin z * xlo, sin z * xhi) with the sign of z resolved
        return sin(z) * (xhi if sign > 0 else xlo)
    psi = al + u + q; om = al + v + q
    K12 = half + half * (cos(b - a) + abssin(b - a, S['ba']))
    S12 = (cos(a) * K12 - abssin(a, S['a']) * C['T12']) if opt12 == 0 else (cos(b) * K12 - abssin(b, S['b']) * C['T12'])
    X2 = half * (cos(a) + abssin(a, S['a'])) + S12
    S5 = cos(u) * (1 + cos(u)) * half + abssin(u, S['u']) * (cos(u) * half - C['T5'])
    P0 = sin(psi) * X2 + cos(psi) * half * (cos(b) + abssin(b, S['b'])) + half + cos(al + u - b) / r2 + S5
    S1 = cos(v) * (1 + cos(v)) * half + abssin(v, S['v']) * (cos(v) * half - C['T1'])
    Ht = half * (cos(t) + abssin(t, S['t'])); Q0 = half + cos(al + v - t) / r2 + S1
    K58 = half + half * (cos(g - e) + abssin(g - e, S['ge'])); He = half * (cos(e) + abssin(e, S['e']))
    F3 = half + cos(g - al) / r2
    if optF == 0:      # 8's bottom side separates 8 from 5:  n.(c8-c5) >= K58,  y5 - y0 >= He
        Fv = -lever(g, S['g'], C['x5lo'], C['x5hi']) + cos(g) * He + K58 + F3
    else:              # 5's top side separates:  n5.(c8-c5) >= K58, y5 - y0 >= He;  eliminate y8, then x8 and x5 by their ranges
        ice = inv(cos(e))
        Fv = cos(g) * He + cos(g) * ice * (K58 - lever(e, S['e'], C['x5lo'], C['x5hi'])) - lever(g - e, S['ge'], C['x8lo'], C['x8hi']) * ice + F3
    cP = sin(g - al - v + q); cF = cos(v - u); cQ = sin(g - al - u + 3 * q)
    cs = cos(om) + sin(om)
    M = cP * cos(psi) + cQ * cs
    N = cP * P0 + cF * Fv + cQ * (cs * Ht + Q0)
    return N - M * K.ls, M, (cP, cF, cQ, sin(psi), cos(psi), cos(om), sin(om), cos(g), cos(e))

# ---------------------------------------------------------------- monotone path
# sectors of a 2-variable block (x, y) cut by x=0, y=0, y=x: (ray1, ray2, signs of x, y, y-x)
SECT2 = [((1, 0), (1, 1), (1, 1, -1)), ((1, 1), (0, 1), (1, 1, 1)), ((0, 1), (-1, 0), (-1, 1, 1)),
         ((-1, 0), (-1, -1), (-1, -1, 1)), ((-1, -1), (0, -1), (-1, -1, -1)), ((0, -1), (1, 0), (1, -1, -1))]
SECT1 = [((1,), None, (1,)), ((-1,), None, (-1,))]
BLOCKS = [(('e', 'g'), ('e', 'g', 'ge')), (('a', 'b'), ('a', 'b', 'ba')), (('t',), ('t',)), (('u',), ('u',)), (('v',), ('v',))]

def part(X, s, hull):
    """the part of X (hull=False) or of hull(X, 0) (hull=True) with sign s; None if empty"""
    l, h = (min(X.a, 0), max(X.b, 0)) if hull else (X.a, X.b)
    if s > 0: l = max(l, 0)
    else: h = min(h, 0)
    return ival(l, h) if l <= h else None

def sectors_of(block, box, hull):
    """list of (rays, sign dict, interval dict) for the sectors of a block that meet the box"""
    names, kinks = block; out = []
    if len(names) == 1:
        for (r, _, (sx,)) in SECT1:
            Xp = part(box[names[0]], sx, False)
            if Xp is None: continue
            out.append(([r], {kinks[0]: sx}, {names[0]: part(box[names[0]], sx, hull)}))
    else:
        x, y = names
        for (r1, r2, (sx, sy, sd)) in SECT2:
            Xp = part(box[x], sx, False); Yp = part(box[y], sy, False)
            if Xp is None or Yp is None: continue
            dd = Yp - Xp
            if not ((dd.b >= 0) if sd > 0 else (dd.a <= 0)): continue
            sg = {kinks[0]: sx, kinks[1]: sy, kinks[2]: sd}
            out.append(([r1, r2], sg, {x: part(box[x], sx, hull), y: part(box[y], sy, hull)}))
    return out

def Hbound(region, rays_block, ray, signs, opt12, optF, C):
    """lower bound of the derivative of G along `ray` (in the variables rays_block) over the region (dict name->interval),
    by the mean value form  H(x) in H(m) + sum_j dH/dx_j(region) (x_j - m_j); also checks positivity of M and the coefficients"""
    seeds = {k: 0 for k in VARS}
    for nm, r in zip(rays_block, ray): seeds[nm] = r
    Vb = {k: D.var(k, region[k], seeds[k]) for k in VARS}
    Gb, Mb, pos = Gfun(Vb, signs, opt12, optF, C)
    if not (Mb.v.a > 0 and all(p.v.a > 0 for p in pos)): return None
    mid = {k: I(region[k].mid) for k in VARS}
    Vm = {k: D.var(k, mid[k], seeds[k]) for k in VARS}
    Gm, _, _ = Gfun(Vm, signs, opt12, optF, C)
    mv = Gm.d
    for k in VARS: mv = mv + Gb.gd[VIX[k]] * (region[k] - mid[k])
    return max(mv.a, Gb.d.a)

def check_G(box, C, verbose=False):
    """box: dict name -> interval for a,b,e,g,t,al,u,v.  Returns (ok, worst_margin, message)."""
    import itertools
    # (S): all deviations small, so that cos > 0 for each of them and sign(sin z) = sign(z) for every kink argument
    if not all(abs(box[k]).b < 0.35 for k in VARS): return False, None, 'angle windows too wide'
    worst = None; nev = 0
    for opt12 in (0, 1):
        for optF in (0, 1):
            for bi, block in enumerate(BLOCKS):
                earlier = [sectors_of(bk, box, False) for bk in BLOCKS[:bi]]
                for cur in sectors_of(block, box, True):
                    for combo in itertools.product(*earlier):
                        region = {k: I(0) for k in VARS}; region['al'] = box['al']
                        signs = {k: 1 for k in ('a', 'b', 'ba', 'e', 'ge', 'g', 't', 'u', 'v')}
                        for (_, sg, iv_) in combo: signs.update(sg); region.update(iv_)
                        rays, sg, iv_ = cur; signs.update(sg); region.update(iv_)
                        for ray in rays:
                            m = Hbound(region, block[0], ray, signs, opt12, optF, C); nev += 1
                            if m is None: return False, None, f'positivity fails at block {block[0]}'
                            if verbose and bi == 0: print(f'   opt {opt12}{optF} block {block[0]} signs {sg} ray {ray}: dG >= {float(m):.5f}')
                            if worst is None or m < worst: worst = m
                            if not (m >= 0): return False, m, f'monotonicity fails: opt {opt12}{optF} block {block[0]} signs {signs} ray {ray}: {float(m):.3e}'
    # zero face: M = 1/2 + c^2 > 0 and G(0,al) = (2 sqrt2 / 3) (1-c)(2c-1) >= 0 for c = cos al >= 1/2
    # (identity proved symbolically for Gfun in zero_face_identity)
    c = iv.cos(box['al'])
    if not (c.a > 0.5): return False, None, 'zero face: |al| too large'
    V = {k: D(0) for k in VARS}; V['al'] = D(box['al'])
    _, M, _ = Gfun(V, {k: 1 for k in ('a', 'b', 'ba', 'e', 'ge', 'g', 't', 'u', 'v')}, 0, 0, C)
    if not (M.v.a > 0): return False, None, 'zero face: M'
    return True, worst, f'ok ({nev} derivative bounds)'

def G_point(ang, C):
    """float evaluation of min over options of G at a point (for numerical cross-checks only)"""
    sg = lambda z: 1 if z >= 0 else -1
    S = dict(a=sg(ang['a']), b=sg(ang['b']), ba=sg(ang['b'] - ang['a']), e=sg(ang['e']), ge=sg(ang['g'] - ang['e']), g=sg(ang['g']), t=sg(ang['t']), u=sg(ang['u']), v=sg(ang['v']))
    V = {k: D(ang[k]) for k in VARS}; best = None
    for o1 in (0, 1):
        for o2 in (0, 1):
            Gd, M, _ = Gfun(V, S, o1, o2, C); val = (float(Gd.v.mid), float(M.v.mid))
            if best is None or val[0] < best[0]: best = val
    return best

def zero_face_identity():
    """Symbolic proof (sympy) that on the face a=b=e=g=t=u=v=0, for every option and every sign pattern, THIS module's Gfun gives
        M = 1/2 + c^2,   N = 3 c^2 + 2 sqrt2 c + 3/2,   c = cos(al),
    for arbitrary leaf constants, and the polynomial identity  N - L* M = (2 sqrt2 / 3) (1-c)(2c-1).
    Returns (ok, list of residuals)."""
    import sympy as sp
    al = sp.symbols('al', real=True); c = sp.cos(al); r2 = sp.sqrt(2)
    class Sym:
        sin = staticmethod(sp.sin); cos = staticmethod(sp.cos); inv = staticmethod(lambda x: 1 / x)
        q = sp.pi / 4; r2 = sp.sqrt(2); ls = 3 + 4 * sp.sqrt(2) / 3; half = sp.Rational(1, 2)
    C = {k: sp.Symbol(k, real=True) for k in ('T12', 'T5', 'T1', 'x5lo', 'x5hi', 'x8lo', 'x8hi')}
    V = {k: sp.Integer(0) for k in VARS}; V['al'] = al
    def red(x):          # normal form: polynomial in cos(al), sin(al) reduced with sin^2 = 1 - cos^2
        x = sp.expand(sp.expand_trig(sp.expand(x))); s_, c_ = sp.symbols('s_ c_')
        x = sp.expand(x.subs({sp.sin(al): s_, sp.cos(al): c_}))
        x = sp.expand(sp.rem(sp.Poly(x, s_), sp.Poly(s_ ** 2 - (1 - c_ ** 2), s_)).as_expr())
        return sp.simplify(x)
    res = []
    for o1 in (0, 1):
        for o2 in (0, 1):
            for sgn in (1, -1):
                S = {k: sgn for k in ('a', 'b', 'ba', 'e', 'ge', 'g', 't', 'u', 'v')}
                Gs, Ms, _ = Gfun(V, S, o1, o2, C, K=Sym)
                Ns = Gs + Ms * Sym.ls
                res += [red(Ms - (sp.Rational(1, 2) + c ** 2)), red(Ns - (3 * c ** 2 + 2 * r2 * c + sp.Rational(3, 2)))]
    cc = sp.Symbol('cc'); res.append(sp.expand((3 * cc ** 2 + 2 * r2 * cc + sp.Rational(3, 2)) - Sym.ls * (sp.Rational(1, 2) + cc ** 2)
                                               - 2 * r2 / 3 * (1 - cc) * (2 * cc - 1)))
    return all(r == 0 for r in res), res

# ---------------------------------------------------------------- leaf handling
def iatan(num, den):
    """rigorous enclosure of atan(num/den), 0 <= num <= den, den > 0: a float guess widened and then
    verified with interval sin/cos (tan is increasing on [0, pi/2))"""
    if num == 0: return I(0)
    x = math.atan2(num, den); eps = 1e-13
    lo_, hi_ = I(x - eps), I(x + eps)
    tl = iv.sin(lo_) / iv.cos(lo_); th = iv.sin(hi_) / iv.cos(hi_); r = I(num) / den
    assert tl.b < r.a and th.a > r.b, 'atan enclosure failed'
    return iv.mpf([x - eps, x + eps])
def ang_k(k):
    """rigorous interval for the angle (radians) of direction k"""
    if k <= MDIR: return iatan(k, MDIR)
    return PI / 2 - iatan(2 * MDIR - k, MDIR)

def window(k0, k1, g0, g1, tilted):
    """interval for the angle deviation from 0 (axis squares) or from 45 deg (tilted squares)"""
    if tilted:
        return ival((ang_k(k0) - PI / 4).a, (ang_k(k1) - PI / 4).b)
    if g0 >= 0 and g0 <= MDIR and g1 >= MDIR: return ival((ang_k(g1) - PI / 2).a, ang_k(g0).b)
    if k1 <= MDIR: return ival(ang_k(k0).a, ang_k(k1).b)
    if k0 >= MDIR: return ival((ang_k(k0) - PI / 2).a, (ang_k(k1) - PI / 2).b)
    return None

TILT = {11, 13, 14}; EIGHT = (1, 2, 5, 8, 10, 11, 13, 14)
# contacts: (A, B, listed separating edges as (owner square, k) with outward normal at theta_owner + 90k deg)
CONTACTS = [(2, 1, [(1, 0), (2, 2)]), (2, 14, [(14, 1)]), (13, 14, [(14, 3), (13, 1)]), (11, 13, [(13, 0), (11, 2)]),
            (10, 11, [(11, 0)]), (13, 8, [(8, 1)]), (8, 5, [(5, 1), (8, 3)])]

def Hsup(rel):          # support function of the unit square, relative angle interval
    return (iabs(iv.cos(rel)) + iabs(iv.sin(rel))) / 2

def x0max_of(LGv):
    """upper bound of Lc - sqrt(19); also checks Lc > L*"""
    assert (I(LGv) / G32 - LS).a > 0
    return (I(LGv) / G32 - iv.sqrt(19)).b
def leaf_test(sq, x0max, verbose=False):
    """sq: dict W-id -> dict(x, y, s (=x+y), d (=x-y): intervals in real units; th: interval of the angle (radians, representative near 0 or 45deg))"""
    x0max = I(x0max)                 # no default: it must come from the instance's container side (x0max_of)
    # 1. contact types
    for (A, B, listed) in CONTACTS:
        dx = sq[A]['x'] - sq[B]['x']; dy = sq[A]['y'] - sq[B]['y']
        for owner, other, sgn in ((B, A, 1), (A, B, -1)):
            for k in range(4):
                phi = sq[owner]['th'] + k * PI / 2
                proj = sgn * (iv.cos(phi) * dx + iv.sin(phi) * dy)          # n.(c_other - c_owner)
                need = 0.5 + Hsup(phi - sq[other]['th'])
                can = not (proj.b < need.a)
                if can and (owner, k) not in listed:
                    return False, None, f'contact {A}-{B}: edge {k} of square {owner} not excluded (proj <= {float(proj.b):.4f}, need >= {float(need.a):.4f})'
    # 2. constants
    a = sq[1]['th']; b = sq[2]['th']; e = sq[5]['th']; g = sq[8]['th']; t = sq[10]['th']
    al = sq[13]['th'] - PI / 4; u = sq[14]['th'] - sq[13]['th']; v = sq[11]['th'] - sq[13]['th']
    box = dict(a=a, b=b, e=e, g=g, t=t, al=al, u=u, v=v)
    # all eight deviations must be small (the derivation uses cos > 0 of each of them, and of their pairwise differences)
    if not all(abs(val).b < 0.35 for val in box.values()): return False, None, 'angle windows too wide'
    dx = sq[2]['x'] - sq[1]['x']; dy = sq[2]['y'] - sq[1]['y']
    T12 = max((iabs(-iv.sin(z) * dx + iv.cos(z) * dy)).b for z in (a, b))
    th13 = sq[13]['th']
    ds = sq[13]['s'] - sq[14]['s']; dd = sq[13]['d'] - sq[14]['d']        # (dx+dy), (dx-dy) of c13 - c14
    T5 = iabs((ds * iv.cos(al) - dd * iv.sin(al)) / R2).b                    # (cos th13, sin th13).(c13-c14)
    ds = sq[11]['s'] - sq[13]['s']; dd = sq[11]['d'] - sq[13]['d']
    T1 = iabs((-dd * iv.cos(al) - ds * iv.sin(al)) / R2).b                   # (-sin th13, cos th13).(c11-c13)
    # The packing lies in a square [x0, x0+L] x [y0, y0+L] inside the engine's container [0,Lc]^2, with
    # 0 <= x0 <= Lc - L <= x0max (L >= sqrt(19) by area).  y0 cancels in the combination; x0 only enters the
    # lever terms, which use x - x0 in [xlo - x0max, xhi].
    C = dict(T12=I(T12), T5=I(T5), T1=I(T1), x5lo=I(sq[5]['x'].a) - x0max, x5hi=I(sq[5]['x'].b), x8lo=I(sq[8]['x'].a) - x0max, x8hi=I(sq[8]['x'].b))
    if verbose:
        print('  box (deg):', {k: (round(math.degrees(float(val.a)), 4), round(math.degrees(float(val.b)), 4)) for k, val in box.items()})
        print('  consts:', {k: round(float(val.b), 5) for k, val in C.items()})
    ok, worst, msg = check_G(box, C, verbose=verbose)
    return ok, worst, msg

def read_leaves(path):
    leaves = []; cur = None
    for line in open(path):
        p = line.split()
        if p[0] == 'LEAF': cur = {'LG': int(p[2]), 'owners': {}}; leaves.append(cur)
        elif p[0] == 'O':
            cur['owners'][int(p[1])] = dict(n=int(p[2]), box=[int(t) for t in p[3:11]], k=[int(t) for t in p[11:15]])
    return leaves

W_OWNER = {15: 0, 16: 1, 6: 2, 5: 3, 4: 4, 17: 5, 18: 6, 8: 7, 7: 8, 19: 9, 13: 10, 9: 11, 3: 12, 14: 13, 11: 14, 1: 15, 2: 16, 12: 17, 10: 18}

RHO = {1: 1, 2: 3, 3: 2, 4: 4, 5: 7, 7: 5, 6: 9, 9: 6, 8: 8, 10: 15, 15: 10, 11: 16, 16: 11, 12: 17, 17: 12, 13: 18, 18: 13, 14: 19, 19: 14}
def squares_from_leaf(leaf, owner_of=W_OWNER, sym='id'):
    """data of the eight squares in W's frame.  sym='rho': use the mirror image of the leaf under the reflection
    (x,y) -> (L-y, L-x), which maps Wainwright's packing to itself (square s -> RHO[s]) and negates angle deviations."""
    sq = {}; LGv = leaf['LG']
    f = lambda p, q: iv.mpf([(I(p) / G32).a, (I(q) / G32).b])
    for s in EIGHT:
        src = s if sym == 'id' else RHO[s]
        o = leaf['owners'][owner_of[src]]; b = o['box']; k0, k1, g0, g1 = o['k']
        w = window(k0, k1, g0, g1, s in TILT)
        if w is None: return None
        if sym == 'id':
            sq[s] = dict(x=f(b[0], b[1]), y=f(b[2], b[3]), s=f(b[4], b[5]), d=f(b[6], b[7]), th=w + (PI / 4 if s in TILT else 0))
        else:
            w = -w
            sq[s] = dict(x=f(LGv - b[3], LGv - b[2]), y=f(LGv - b[1], LGv - b[0]), s=f(2 * LGv - b[5], 2 * LGv - b[4]), d=f(b[6], b[7]), th=w + (PI / 4 if s in TILT else 0))
    return sq

if __name__ == '__main__':
    if sys.argv[1] == 'identity':
        print('zero-face identity:', zero_face_identity()); sys.exit()
    for path in [p for p in sys.argv[1:] if not p.startswith('-')]:
        for i, leaf in enumerate(read_leaves(path)):
            sq = squares_from_leaf(leaf)
            if sq is None: print(path, 'leaf', i, 'FAIL: angle window not of the expected form'); continue
            ok, worst, msg = leaf_test(sq, x0max_of(leaf['LG']), verbose='-v' in sys.argv)
            print(path.split('/')[-1], 'leaf', i, 'PASS' if ok else 'FAIL', msg, '' if worst is None else f'(min derivative bound {float(worst):.4f})')
