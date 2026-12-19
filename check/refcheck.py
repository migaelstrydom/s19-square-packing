"""Slow reference checker in Python (exact integers), written by the author of proof/CERTIFICATE.md
directly from that document, to validate the specification on small traces and to cross-check
check/sqcheck.c (differential testing).  Not the checker of record; see proof/INDEPENDENCE.md.

    python check/refcheck.py INSTANCE TRACE [-r o:k:lo:hi,...] [-l LEAFFILE]
"""
if not __debug__: raise RuntimeError('the checks in this file are assert statements: do not run Python with -O or PYTHONOPTIMIZE')
import sys, math

MD = 1 << 22; TWO61 = 1 << 61
class Reject(Exception): pass
def req(c, msg):
    if not c: raise Reject(msg)

def cdiv(a, b): return -((-a) // b)
def dirk(k): return (MD, k) if k <= MD else (2 * MD - k, MD)

def read_instance(path):
    t = [int(x) for x in open(path).read().split()]; p = 0
    def nx():
        nonlocal p; p += 1; return t[p - 1]
    LG = nx(); NO = nx(); req(0 < LG <= 1 << 36 and 1 <= NO <= 20, 'instance header'); cells = []
    for i in range(NO):
        npc = nx(); req(1 <= npc <= 3, 'pieces'); pcs = []
        for _ in range(npc):
            nh = nx(); req(3 <= nh <= 8, 'nh'); hs = []
            for _ in range(nh):
                a, b, q = nx(), nx(), nx(); req(abs(a) <= 1 << 20 and abs(b) <= 1 << 20 and (a, b) != (0, 0) and abs(q) <= 1 << 62, 'hp'); hs.append((a, b, q))
            pcs.append(hs)
        cells.append(pcs)
    req(p == len(t), 'trailing instance data')
    return LG, NO, cells

class Row:
    __slots__ = ('ka', 'kb', 'L', 'u', 'uu', 'R', 'W')
    def __init__(self, ka, kb, L):
        req(0 <= ka < kb <= 2 * MD, 'angle interval'); self.ka, self.kb, self.L = ka, kb, list(L)
        km = ka + (kb - ka) // 2; ux, uy = dirk(km); self.u = (ux, uy); self.uu = ux * ux + uy * uy; R = W = None
        for k in (ka, kb):
            ex, ey = dirk(k); s = math.isqrt((ex * ex + ey * ey) << 32)
            dot = ux * ex + uy * ey; crs = abs(ux * ey - uy * ex)
            rc = (self.uu * s << 15) // (dot + crs); wc = ((ex + ey) << 47) // (s + 1)
            R = rc if R is None else min(R, rc); W = wc if W is None else min(W, wc)
        self.R, self.W = R, W
    def copy(self):
        r = Row.__new__(Row)
        for f in Row.__slots__: setattr(r, f, getattr(self, f))
        r.L = list(self.L); return r

def pair(h1, h2, v):
    a1, b1, q1 = h1; a2, b2, q2 = h2; vx, vy = v
    d = a1 * b2 - b1 * a2; c1 = vx * b2 - vy * a2; c2 = a1 * vy - b1 * vx
    if d <= 0 or c1 < 0 or c2 < 0: return None
    r = cdiv(c1 * q1 + c2 * q2, d)
    return r if abs(r) <= TWO61 else None

def sup(L, v):
    best = None
    for t in range(len(L)):
        r = pair(L[t - 1], L[t], v)
        if r is not None and (best is None or r < best): best = r
    return best

def normals(u): ux, uy = u; return [(ux, uy), (-uy, ux), (-ux, -uy), (uy, -ux)]

def V(A, Q, rowsj):
    nA = normals(A.u); hqA = []
    for n in nA:
        h = sup(Q, (-n[0], -n[1])); req(h is not None, 'V: undefined sup over Q'); hqA.append(h)
    for B in rowsj:
        D = abs(A.u[0] * B.u[0] + A.u[1] * B.u[1]) + abs(A.u[0] * B.u[1] - A.u[1] * B.u[0])
        sB = B.R * D // B.uu; sA = A.R * D // A.uu
        for t, n in enumerate(normals(B.u)):
            hb = sup(B.L, nA[t]); req(hb is not None and hb + hqA[t] < A.R + sB, 'V fails (normal of A)')
            xb = sup(B.L, n); hq = sup(Q, (-n[0], -n[1]))
            req(xb is not None and hq is not None and xb + hq < B.R + sA, 'V fails (normal of B)')

def cap(L, s, e, c, drops):
    n = len(L); req(0 <= s < n and 0 <= e < n, 'cap index'); ln = (e - s) % n + 1; req(ln <= n - 1, 'cap length')
    M = [L[(e + 1 + t) % n] for t in range(n - ln)] + [c, L[e]]; req(len(M) <= 24, 'list too long')
    req(len(drops) <= 24, 'nd')
    for d in drops: req(0 <= d < len(M) and len(M) >= 4, 'drop'); del M[d]
    return M

def empty_by(L, c): a, b, q = c; s = sup(L, (-a, -b)); req(s is not None and s < -q, 'emptiness test fails')
def walls(row, LG): W = row.W; return [(0, -1, -W), (1, 0, LG - W), (0, 1, LG - W), (-1, 0, -W)]

class Checker:
    def __init__(self, inst, win, data, leaf_path=None):
        self.LG, self.NO, self.cells = read_instance(inst); self.d = data; self.p = 0; self.nrec = 0
        self.win = [(0, 2 * MD)] * self.NO
        for i, w in win.items(): req(0 <= i < self.NO and 0 <= w[0] < w[1] <= 2 * MD, 'window'); self.win[i] = w
        self.leaf = open(leaf_path, 'w') if leaf_path else None; self.nleaf = 0
        self.on_cut = None                     # optional callback(record number, row, half-plane) for proof/controls.py
    def byte(self): req(self.p < len(self.d), 'truncated'); self.p += 1; return self.d[self.p - 1]
    def u(self):
        v = 0
        for i in range(10):
            c = self.byte(); v |= (c & 127) << (7 * i)
            if not c & 128:
                req(c != 0 or i == 0, 'non-canonical varint'); req(v < 1 << 64, 'varint overflow'); return v
        raise Reject('varint too long')
    def s(self): v = self.u(); return (v >> 1) ^ -(v & 1)
    def tag(self): self.nrec += 1; t = self.byte(); req(1 <= t <= 15, 'bad tag'); return t
    def drops(self): nd = self.u(); req(nd <= 24, 'nd'); return [self.u() for _ in range(nd)]
    def hp(self):
        a, b, q = self.s(), self.s(), self.s(); req(abs(a) <= 1 << 20 and abs(b) <= 1 << 20 and (a, b) != (0, 0) and abs(q) <= 1 << 62, 'hp range'); return (a, b, q)

    def build(self, row):
        while True:
            t = self.tag()
            if t == 2:
                m = self.u(); req(m <= 3, 'wall'); s, e = self.u(), self.u(); row.L = cap(row.L, s, e, walls(row, self.LG)[m], self.drops())
            elif t == 3:
                m = self.u(); req(m <= 3, 'wall'); empty_by(row.L, walls(row, self.LG)[m]); return None
            elif t == 1: return row
            else: raise Reject('unexpected record while building a row')

    def run(self):
        d = self.d; req(d[:4] == b'SQXT', 'magic'); self.p = 4
        req(self.u() == 1, 'version'); req(self.u() == self.NO and self.u() == self.LG, 'header NO/LG')
        for i in range(self.NO): req((self.u(), self.u()) == self.win[i], 'header windows')
        S = [[] for _ in range(self.NO)]; early = False
        for i in range(self.NO):
            lo, hi = self.win[i]
            for pc in self.cells[i]:
                for t in range(8):
                    a = lo + (hi - lo) * t // 8; b = lo + (hi - lo) * (t + 1) // 8
                    if b > a:
                        r = self.build(Row(a, b, pc))
                        if r: S[i].append(r)
            if not S[i]: early = True; break
        if early:
            req(self.tag() == 12, 'init ended early: DEAD required'); nopen = 0
        else: nopen = self.node(S)
        nrec = self.nrec; req(self.tag() == 15, 'END expected'); req(self.u() == nrec, 'END count'); claim = self.u()
        req(claim == (1 if nopen else 0), 'END claim'); req(self.p == len(d), 'bytes after END')
        return nopen

    def node(self, S):
        while True:
            t = self.tag()
            if t in (4, 5):
                i, k, j = self.u(), self.u(), self.u(); req(i < self.NO and j < self.NO and i != j and k < len(S[i]), 'cut/kill index')
                A = S[i][k]
                if t == 4:
                    s, e = self.u(), self.u(); c = self.hp(); dr = self.drops(); n = len(A.L)
                    req(s < n and e < n, 'cut index'); ln = (e - s) % n + 1
                    Q = [A.L[(s - 1 + x) % n] for x in range(ln + 1)] + [(-c[0], -c[1], -c[2])]
                    if self.on_cut: self.on_cut(self.nrec, A, c)
                    V(A, Q, S[j]); A.L = cap(A.L, s, e, c, dr)
                else:
                    V(A, A.L, S[j]); S[i][k] = S[i][-1]; S[i].pop()
            elif t == 6:
                i, pos = self.u(), self.u(); req(i < self.NO and pos < len(S[i]), 'halve index'); A = S[i][pos]
                req(A.kb - A.ka >= 2, 'halve width'); km = A.ka + (A.kb - A.ka) // 2
                kids = [r for r in (self.build(Row(A.ka, km, A.L)), self.build(Row(km, A.kb, A.L))) if r]
                S[i][pos:pos + 1] = kids
            elif t == 12: req(any(not r for r in S), 'DEAD but no owner empty'); return 0
            elif t == 13: req(all(S), 'OPEN with an empty owner'); self.dump(S); return 1
            elif t == 14: raise Reject('ABORT')
            elif t == 7:
                o, dd, X = self.u(), self.u(), self.s(); req(o < self.NO and dd <= 1 and abs(X) <= 1 << 62, 'brpos')
                c0 = (1, 0, X) if dd == 0 else (0, 1, X); c1 = (-c0[0], -c0[1], -X); tot = 0
                for c in (c0, c1):
                    C = [[r.copy() for r in rows] for rows in S]; rows = C[o]; last = -1; dead = set()
                    while True:
                        t2 = self.tag()
                        if t2 == 10: break
                        req(t2 in (8, 9), 'clip batch record expected'); k = self.u(); req(last < k < len(rows), 'clip index'); last = k
                        if t2 == 8: s, e = self.u(), self.u(); rows[k].L = cap(rows[k].L, s, e, c, self.drops())
                        else: empty_by(rows[k].L, c); dead.add(k)
                    C[o] = [r for x, r in enumerate(rows) if x not in dead]
                    tot += self.node(C)
                return tot
            elif t == 11:
                o, n, half = self.u(), self.u(), self.u(); req(o < self.NO and n == len(S[o]) and 1 <= half <= n - 1, 'brrows')
                perm = [self.u() for _ in range(n)]; req(sorted(perm) == list(range(n)), 'perm')
                S[o] = [S[o][x] for x in perm]; tot = 0
                for part in (S[o][:half], S[o][half:]):
                    C = [[r.copy() for r in rows] for rows in S]; C[o] = [r.copy() for r in part]; tot += self.node(C)
                return tot
            else: raise Reject('unexpected record in node')

    def dump(self, S):
        self.nleaf += 1
        if not self.leaf: return
        LG = self.LG; f = self.leaf; f.write(f'LEAF {self.nleaf} {LG} {self.NO}\n')
        dirs = [((1, 0), LG), ((-1, 0), LG), ((0, 1), LG), ((0, -1), LG), ((1, 1), 2 * LG), ((-1, -1), 2 * LG), ((1, -1), LG), ((-1, 1), LG)]
        for i, rows in enumerate(S):
            m = []
            for v, triv in dirs:
                vals = [sup(r.L, v) for r in rows]; m.append(max(triv if x is None else x for x in vals))
            xmax, mxn, ymax, myn, smax, msn, dmax, mdn = m
            k0 = min(r.ka for r in rows); k1 = max(r.kb for r in rows)
            iv = sorted((r.ka, r.kb) for r in rows); cur = iv[0][1]; best = 0; g0 = g1 = -1
            for ka, kb in iv[1:]:
                if ka - cur > best: best = ka - cur; g0, g1 = cur, ka
                cur = max(cur, kb)
            f.write(f'O {i} {len(rows)} {-mxn} {xmax} {-myn} {ymax} {-msn} {smax} {-mdn} {dmax} {k0} {k1} {g0} {g1}\n')
        f.flush()

if __name__ == '__main__':
    args = sys.argv[1:]; win = {}; leaf = None; pos = []
    while args:
        a = args.pop(0)
        if a == '-r':
            for tok in args.pop(0).split(','):
                o, k, lo, hi = tok.split(':'); req(k == 'k', 'window syntax'); win[int(o)] = (int(lo), int(hi))
        elif a == '-l': leaf = args.pop(0)
        else: pos.append(a)
    try:
        data = open(pos[1], 'rb').read() if len(pos) > 1 and pos[1] != '-' else sys.stdin.buffer.read()
        ck = Checker(pos[0], win, data, leaf); n = ck.run()
        print(f'records={ck.nrec} bytes={len(data)}')
        print('ACCEPT INFEASIBLE' if n == 0 else f'ACCEPT OPEN leaves={n}')
    except (Reject, IndexError) as ex:
        print('REJECT', ex); sys.exit(1)
