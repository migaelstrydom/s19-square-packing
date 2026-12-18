# The certificate format and the checker's acceptance theorem

This document specifies the *certificate* (a binary *trace*) that the search engine `src/sqx.c`
writes when the environment variable `TRACE` is set, and exactly what a *checker* must do with it.
It is meant to be sufficient, together with sections 1–4 of `PROOF.md`, to write a checker without
reading the engine. The checker in `check/sqcheck.c` was written from this document alone
(see `proof/INDEPENDENCE.md`).

**Trust boundary.** The engine is *not* trusted: everything it writes is either structure ("which
operation to try next") or a number that the checker re-derives or verifies. Soundness rests on the
checker, on the instance file (written by `proof/cells.py`) and on the arithmetic of this document.
A wrong or malicious trace can make the checker *reject*; it cannot make it accept a false statement.

Contents: 1 inputs · 2 arithmetic conventions · 3 rows and their derived integers · 4 support bounds ·
5 the overlap test (★) · 6 encoding · 7 records and their semantics · 8 grammar · 9 what the checker
outputs · 10 the acceptance theorem · 11 required rejections · 12 engine correspondence.

---

## 1. Inputs

### 1.1 Instance file (text, written by `proof/cells.py`, `Layout.write`)

Whitespace-separated decimal integers:

    LG NO
    then for each owner i = 0 .. NO-1:
        np                                   number of convex pieces of cell i
        for each piece p = 0 .. np-1:
            nh                               number of half-planes of the piece
            a b q   (nh times)               half-plane  a*X + b*Y <= q

Constraints (reject the instance otherwise): `0 < LG <= 2^36`; `1 <= NO <= 20`; `1 <= np <= 3`;
`3 <= nh <= 8`; `|a|, |b| <= 2^20`, `(a, b) != (0, 0)`; `|q| <= 2^62`. The cell of owner `i` is the
union of its pieces; a piece is the intersection of its half-planes. (In this project every cell has
one piece, given counter-clockwise.)

Coordinates `X, Y` are real numbers in units of `2^-32`: the point `(X, Y)` is `(X/2^32, Y/2^32)`.
The container is `K = [0, Lc]^2` with `Lc = LG / 2^32`, i.e. `0 <= X, Y <= LG`.

### 1.2 Angle windows

For each owner `i` a window `[klo_i, khi_i]` of integers with `0 <= klo_i < khi_i <= 2^23`. Default
`[0, 2^23]`. The checker takes non-default windows from its command line as a comma-separated list
of tokens `i:k:klo:khi` (the same syntax as the engine's `RESTRICT` variable in its `k` form); an
owner listed twice takes the last token. The trace header repeats the windows; they must be equal.

## 2. Arithmetic conventions

All quantities are integers; the checker uses no floating point.
`floor(a/b)` and `ceil(a/b)` (b > 0) are the mathematical floor and ceiling (careful with C's
truncating division for negative `a`). `isqrt(N)` = `floor(sqrt(N))` for `N >= 0`, computed exactly
(e.g. Newton's method on unsigned 128-bit integers). `cross(p, q) = p.x*q.y - p.y*q.x`.

**Directions.** For an integer `0 <= k <= 2^23`

    dir(k) = (2^22, k)            if k <= 2^22
             (2^23 - k, 2^22)     if k >  2^22 .

`phi(k)` = the angle of `dir(k)` is strictly increasing from `phi(0) = 0°` to `phi(2^23) = 90°`, with
`phi(2^22) = 45°`. *Fact D:* `phi(k + 2^22) - phi(k) <= 45°` for `0 <= k <= 2^22` (it equals
`90° - atan(1-s) - atan(s)`, `s = k/2^22`, and `atan(1-s) + atan(s) >= 45°` because `atan` is concave on
`[0, 1]`), hence `phi(k') - phi(k) <= 45°` whenever `0 <= k' - k <= 2^22`.

## 3. Rows

### 3.1 Data

The state of a *node* is, for each owner `i`, an ordered list of *rows*. A row is

* an angle interval `ka < kb` with `0 <= ka < kb <= 2^23`, meaning the closed interval of angles
  `[phi(ka), phi(kb)]`;
* an ordered list `L = (L[0], ..., L[n-1])`, `3 <= n <= 24`, of half-planes `(a, b, q)`
  (`a*X + b*Y <= q`), each with `|a|, |b| <= 2^20`, `(a, b) != (0, 0)`, `|q| <= 2^62`.

The *region* of the row is `P = K ∩ {(X, Y) : all half-planes of L hold}`. The order of `L` matters
only for (i) which pairs of half-planes are tried in section 4 and (ii) how indices in the trace are
interpreted; the region does not depend on it. In the engine `L` is a convex polygon's edges in
counter-clockwise order, but the checker must not rely on that for soundness.

**Pose.** For a unit square with centre `(x, y)` and angle `θ` (the direction of one of its sides),
the *pose* is in the row if some representative of `θ` modulo 90° lies in `[phi(ka), phi(kb)]` and
`(2^32 x, 2^32 y)` lies in `P`.

### 3.2 Derived integers (computed by the checker from `ka, kb` only)

    km = ka + floor((kb - ka) / 2);   u = (ux, uy) = dir(km);   uu = ux^2 + uy^2.
    For each end e = (ex, ey) in { dir(ka), dir(kb) }:
        ee  = ex^2 + ey^2
        s   = isqrt(ee * 2^32)                       ( = floor(|e| * 2^16) )
        dot = ux*ex + uy*ey                           ( >= 0 )
        crs = | ux*ey - uy*ex |
        rc  = floor( uu * s * 2^15 / (dot + crs) )
        wc  = floor( (ex + ey) * 2^47 / (s + 1) )
    R = min of rc over the two ends,   W = min of wc over the two ends.

These are exactly the engine's values; a checker must use these formulas (the trace's indices refer
to lists built with these `W`).

*Core (Lemma A of PROOF.md §4).* Since `s/2^16 <= |e|`, `R*(u.e + |u x e|) <= 2^32 * uu * |e| / 2` at
both ends. The deviation `δ` between `u` and an angle of the interval satisfies `|δ| <= 45°` (Fact D:
`km - ka <= 2^22` and `kb - km <= 2^22`), and `cos δ + |sin δ|` increases with `|δ|` on `[0°, 45°]`, so
for every angle of the interval a square of half-side `r = R / (2^32 |u|)` rotated by `δ` against the
unit square satisfies `r (cos δ + |sin δ|) <= 1/2`, i.e. lies inside it. Hence: *a unit square whose
pose is in the row contains* `core(C) = { p : |(p - C).u| <= R, |(p - C).u⊥| <= R }` (in units `2^-32`,
`C` the centre). Its support along a vector `v` is `R (|u.v| + |u x v|) / uu`; along `±u, ±u⊥` it is `R`.

*Wall offset.* Since `(s + 1)/2^16 > |e|`, `wc <= 2^32 (ex + ey) / (2|e|) = 2^32 h(phi)` at the end
`e`; `cos θ + sin θ` is concave on `[0°, 90°]`, so `W <= 2^32 h(θ)` for every angle of the interval,
and by (Wall) of PROOF.md §1 the centre of a square in `K` with such an angle satisfies
`W <= X <= LG - W` and `W <= Y <= LG - W`. The four *wall half-planes* of a row are

    wall 0: ( 0, -1, -W)      wall 1: ( 1, 0, LG - W)      wall 2: ( 0, 1, LG - W)      wall 3: (-1, 0, -W)

The four *core normals* of a row are `n_t = rot^t(u)`, `t = 0..3`, with `rot(x, y) = (-y, x)`:
`n_0 = (ux, uy)`, `n_1 = (-uy, ux)`, `n_2 = (-ux, -uy)`, `n_3 = (uy, -ux)`.

## 4. Support bounds

For two half-planes `h1 = (a1, b1, q1)`, `h2 = (a2, b2, q2)` and an integer vector `v = (vx, vy)`:

    d  = a1*b2 - b1*a2
    c1 = vx*b2 - vy*a2          ( = cross(v, n2) )
    c2 = a1*vy - b1*vx          ( = cross(n1, v) )
    pair(h1, h2; v) = ceil( (c1*q1 + c2*q2) / d )   provided d > 0, c1 >= 0, c2 >= 0
                      and the result r satisfies |r| <= 2^61;  otherwise "invalid".

Then `d*v = c1*n1 + c2*n2`, so for every point of `h1 ∩ h2`: `v.(X,Y) <= pair(h1, h2; v)` (weak duality).

For a list `L` of `m` half-planes, the **list bound** is

    sup(L; v) = min over t = 0..m-1 of pair(L[(t-1) mod m], L[t]; v), over the valid ones;
                undefined if none is valid.

So `v.(X, Y) <= sup(L; v)` on the intersection of the half-planes of `L`. The checker may in addition
try other pairs of `L` and take the minimum (still sound), but it must try at least all cyclically
adjacent pairs: the engine's own bound is always one of those, so the list bound is never weaker than
the bound the engine used, and every step the engine verified passes.

*Ranges.* Every vector used below has components of absolute value at most `2^23`; with the bounds of
3.1 one has `|d| <= 2^41`, `|c1|, |c2| <= 2^44`, `|c1*q1 + c2*q2| <= 2^107`: 128-bit signed
arithmetic suffices. The cap `2^61` keeps every sum formed below far inside the 128-bit range (the
engine uses it to stay inside 64 bits). `R < 2^54`, `uu < 2^46`, and `R*D < 2^101` below.

## 5. The overlap test (★)

Let `A` be a row of owner `i`, `j != i` another owner, and `Q` a list of half-planes ("the removed
set"). **V(A, Q, j)** holds iff, with `nA_t` the core normals of `A` and

    hqA_t = sup(Q; -nA_t)                                   (t = 0..3, all must be defined),

for **every** row `B` of owner `j` in the current node (with core normals `nB_t`, list `L_B`):

    D  = |uA.uB| + |cross(uA, uB)|
    sB = floor(R_B * D / uu_B)          support of core B along any core normal of A, rounded down
    sA = floor(R_A * D / uu_A)          support of core A along any core normal of B, rounded down
    for t = 0..3, with all sup's defined:
        sup(L_B; nA_t) + hqA_t            <  R_A + sB                         (normal of A)
        sup(L_B; nB_t) + sup(Q; -nB_t)    <  R_B + sA                         (normal of B)

(strict inequalities, evaluated exactly). If owner `j` has no rows, V holds vacuously (this is sound:
an owner with no rows already proves that no configuration reaches the node).

*Meaning.* This is condition (★) of PROOF.md §4 for all eight core side normals: for every centre `a`
in the region of `Q`, every row `B` of `j` and every centre `b` in `B`'s region, `n.(b - a)` is
strictly less than the sum of the two cores' supports along `n` for all eight normals `n`, so no side
line of either core separates the cores; the cores, hence the two unit squares, have intersecting
interiors. Since (by the invariant, section 10) the pose of square `j` is in some row of `j`, no
configuration reaching the node has square `i` with angle in `A`'s interval and centre in `Q`.

## 6. Encoding

The trace is a byte string:

    header:  the 4 bytes "SQXT", then varints: version (= 1), NO, LG, and klo_i, khi_i for i = 0..NO-1
    then a sequence of records; each record is one tag byte followed by its fields.

* `u` fields: unsigned LEB128 varint (7 bits per byte, least significant group first, high bit set on
  every byte but the last), at most 10 bytes, value `< 2^64`, **canonical** (the last byte is non-zero
  unless the varint is the single byte `0x00`).
* `s` fields: signed, zigzag-mapped then written as `u`: `u = 2s` for `s >= 0`, `u = -2s - 1` for
  `s < 0`.

Every field must lie in its stated range (section 7), otherwise the trace is rejected.

| tag | name | fields |
|---|---|---|
| 1 | `PUSH` | — |
| 2 | `WCAP` | `m:u s:u e:u nd:u drop_1:u … drop_nd:u` |
| 3 | `WEMPTY` | `m:u` |
| 4 | `CUT` | `i:u k:u j:u s:u e:u a:s b:s q:s nd:u drop_1:u … drop_nd:u` |
| 5 | `KILL` | `i:u k:u j:u` |
| 6 | `HALVE` | `i:u pos:u` |
| 7 | `BRPOS` | `o:u d:u X:s` |
| 8 | `BCAP` | `k:u s:u e:u nd:u drop_1:u … drop_nd:u` |
| 9 | `BEMPTY` | `k:u` |
| 10 | `CLIPEND` | — |
| 11 | `BRROWS` | `o:u n:u half:u perm_0:u … perm_{n-1}:u` |
| 12 | `DEAD` | — |
| 13 | `OPEN` | — |
| 14 | `ABORT` | — |
| 15 | `END` | `nrec:u claim:u` |

Any other tag byte is an error.

## 7. Operations

### 7.1 CAP — adding a half-plane and dropping others

`CAP(L, s, e, c, drops)` for a list `L` of length `n`, indices `0 <= s, e < n`, a half-plane `c`:

    len = ((e - s) mod n) + 1;                       require len <= n - 1
    L'  = ( L[(e+1) mod n], L[(e+2) mod n], ..., L[(s-1) mod n],  c,  L[e] )      (n - len + 2 entries)
    require length(L') <= 24
    then for each drop index d in order: require 0 <= d < length and length >= 4; delete entry d
    (later entries move down by one).

(`L[s..e-1]`, which the engine's new chord made redundant, are dropped; each further `drop` is a
half-plane the engine discarded to keep the polygon small.) **Soundness:** whatever `s, e, drops`
are, `L'` is a sub-list of `L` plus `c`, so the region of `L'` contains `region(L) ∩ {c}`.
At most 24 drops per record.

### 7.2 Building a row (initial rows and the two halves of a split)

A row is *built* from `(ka, kb)` and a starting list `L0`: the checker computes `R, W, u` (3.2), sets
`L = L0`, and reads records:

* `WCAP m s e drops` (`0 <= m <= 3`): `L = CAP(L, s, e, wall_m, drops)` with the row's own `W`.
* `WEMPTY m`: require `sup(L; (-a, -b))` defined and `< -q` for `wall_m = (a, b, q)` (then no point
  of `L` satisfies `wall_m`); the row is **discarded**; building ends.
* `PUSH`: the row is appended to the list being built; building ends.

Any other record is an error. Soundness: every pose of the row (with this angle interval) has its
centre in `region(L) ∩ wall_m` (section 3.2), so the operations keep every pose.

### 7.3 Records inside a node

* `CUT i k j s e a b q drops`: `i, j < NO`, `j != i`, `k <` number of rows of owner `i`; `A` = row
  `k` of `i` with list `L` (length `n`); `|a|, |b| <= 2^20`, `(a, b) != (0, 0)`, `|q| <= 2^62`.
  Let `Q = ( L[(s-1) mod n], L[s], L[s+1], ..., L[e], (-a, -b, -q) )` (indices mod `n`, `len + 2`
  entries with `len` as in 7.1). Require **V(A, Q, j)**. Then `L = CAP(L, s, e, (a, b, q), drops)`.
  *Soundness:* the region of the old row minus the region of the new one lies in
  `region(L) ∩ {a X + b Y > q}`, which is inside the intersection of `Q`'s half-planes; V excludes
  all of it.
* `KILL i k j`: as above with `Q = L` (the whole list of row `k`). Require **V(A, L, j)**. Then
  row `k` is removed: if it is not the last row, the last row is moved into position `k`; the
  number of rows of `i` decreases by one.
* `HALVE i pos`: `pos <` number of rows of `i`; `A` = row `pos` with `kb - ka >= 2`;
  `km = ka + floor((kb - ka)/2)`. The checker builds (7.2) the row `(ka, km)` and then the row
  `(km, kb)`, both starting from a copy of `A`'s list (records of the first build come first).
  Row `pos` is replaced by the built rows that were pushed (0, 1 or 2, in this order; rows after
  `pos` move accordingly). *Soundness:* the two intervals cover `A`'s interval.

### 7.4 Branching

* `BRPOS o d X` (`o < NO`, `d ∈ {0, 1}`, `|X| <= 2^62`): two children. Child 0 uses the half-plane
  `c0 = (1, 0, X)` if `d = 0`, `(0, 1, X)` if `d = 1`; child 1 uses `c1 = -c0`, i.e. `(-1, 0, -X)` or
  `(0, -1, -X)`. Every centre satisfies `c0` or `c1`. Each child starts from a copy of the parent's
  state and first reads a *clip batch* for the rows of owner `o`:
  * `BCAP k s e drops`: row `k` of `o`: `L = CAP(L, s, e, c, drops)` (`c` = the child's half-plane);
  * `BEMPTY k`: require `sup(L_k; (-a, -b)) < -q` for the child's half-plane `c = (a, b, q)`; row `k`
    is marked for removal;
  * `CLIPEND`: the marked rows are removed, the others keep their relative order; the batch ends.

  In a batch the row indices `k` refer to the list before the batch and must be strictly
  increasing and `<` the number of rows of `o`. After `CLIPEND` the child continues as a node. The
  second child is processed after the whole subtree of the first, from the parent's state at the
  `BRPOS` record.
* `BRROWS o n half perm_0 … perm_{n-1}`: `n` = current number of rows of `o`, `1 <= half <= n - 1`,
  `perm` a permutation of `0..n-1`. The rows of `o` are reordered (`new[t] = old[perm_t]`); child 0
  keeps rows `new[0..half-1]` of `o`, child 1 keeps `new[half..n-1]`; all other owners are copied.
  Each child then continues directly as a node (no clip batch). *Coverage:* the two children's rows
  of `o` together are the parent's rows.

### 7.5 Leaves

* `DEAD`: require that some owner has no rows. The leaf is closed.
* `OPEN`: require that every owner has at least one row. The checker writes a leaf (section 9).
* `ABORT`: the engine gave up (row limit). The checker stops reading and does **not** accept.

## 8. Grammar

    trace  := header  init  node  END
    init   := for i = 0..NO-1, for each piece p of cell i (file order), for t = 0..7:
                  a = klo_i + floor((khi_i - klo_i) * t / 8),  b = klo_i + floor((khi_i - klo_i) * (t+1) / 8);
                  if b > a: build (7.2) the row (a, b) with L0 = the half-planes of piece p (file order),
                            appending it to owner i if pushed;
              after the last (p, t) of owner i: if owner i has no rows, init ends here, and the
              node that follows must be exactly DEAD (owners after i were never initialised).
    node   := { CUT | KILL | HALVE }*  ( DEAD | OPEN | ABORT | BRPOS child child | BRROWS node node )
    child  := { BCAP | BEMPTY }*  CLIPEND  node

`END nrec claim`: `nrec` must equal the number of records read before `END` (every tag byte counts,
including `PUSH` and `CLIPEND`; the header does not). `claim` must be `0` if the tree has no `OPEN`
leaf, `1` if it has at least one; `2` (aborted) is never accepted. There must be no byte after `END`.
A trace that ends early, or whose tree is incomplete, is rejected.

*Coverage of the initial rows* is guaranteed by construction: for each piece, the eight closed
intervals `[a, b]` (those with `b > a`) cover `[klo_i, khi_i]` (consecutive ones share end points; an
interval with `a = b` is a single point that its neighbours contain), and the pieces cover the cell.
The checker builds the initial rows itself; the trace only supplies their wall clips.

## 9. Output

The checker reads the instance, the windows and the trace, and on success prints one line

    ACCEPT INFEASIBLE                     (no OPEN leaf)
    ACCEPT OPEN leaves=<N>                (N >= 1 OPEN leaves)

(possibly followed or preceded by statistics lines that do not start with `ACCEPT`) and exits with
status 0. On any failure it prints a line starting with `REJECT` and exits with a non-zero status;
it never prints a line starting with `ACCEPT` in that case.

**Leaf dump.** If a leaf file is requested, then for the `N`-th `OPEN` leaf (`N = 1, 2, ...` in trace
order) the checker writes, from its own state,

    LEAF N LG NO
    O i n xmin xmax ymin ymax smin smax dmin dmax k0 k1 g0 g1        (one line per owner i = 0..NO-1)

`n` = number of rows of `i`. Over all rows `B` of `i` (list `L`):

    xmax = max_B sup(L; ( 1,  0))      xmin = -max_B sup(L; (-1,  0))
    ymax = max_B sup(L; ( 0,  1))      ymin = -max_B sup(L; ( 0, -1))
    smax = max_B sup(L; ( 1,  1))      smin = -max_B sup(L; (-1, -1))       (s = X + Y)
    dmax = max_B sup(L; ( 1, -1))      dmin = -max_B sup(L; (-1,  1))       (d = X - Y)

where an undefined `sup` is replaced by the trivial bound valid on `K`: `LG` for `(±1, 0)`, `(0, ±1)`,
`(1, -1)`, `(-1, 1)`, and `2 LG` for `(±1, ±1)` with equal signs. (The engine substitutes looser trivial
bounds; with the CCW lists it produces this never happens.) `k0 = min ka`, `k1 = max kb`.
Gap: sort the rows by `ka` (ties in any order), `cur = kb` of the first, `best = 0`, `g0 = g1 = -1`;
for each further row in order: if `ka - cur > best` then `best = ka - cur, g0 = cur, g1 = ka`; then
`cur = max(cur, kb)`. (Every row has `kb <= g0` or `ka >= g1`.) All numbers are decimal integers
separated by single spaces. This is the format of the engine's `LEAFDUMP`, read by
`proof/endgame.py` (`read_leaves`).

## 10. The acceptance theorem

Let the instance give `LG`, `NO`, the cells `C_0..C_{NO-1}` and the windows. A *consistent
configuration* is a family of `NO` closed unit squares with pairwise disjoint interiors, all
contained in `K = [0, LG/2^32]^2`, such that for each `i` the centre of square `i` lies in `C_i`
and some representative of its angle modulo 90° lies in `[phi(klo_i), phi(khi_i)]`.

**Theorem.** If the checker prints `ACCEPT INFEASIBLE`, no consistent configuration exists. If it
prints `ACCEPT OPEN leaves=N`, then every consistent configuration has, for at least one of the `N`
leaves written to the leaf file, and for every owner `i`, centre `(x, y)` with
`xmin <= 2^32 x <= xmax`, `ymin <= 2^32 y <= ymax`, `smin <= 2^32 (x + y) <= smax`,
`dmin <= 2^32 (x - y) <= dmax`, and an angle representative `θ` in `[phi(k0), phi(k1)]` that is not in
the open interval `(phi(g0), phi(g1))` when `g0 >= 0`.

*Proof sketch.* Attach to every node of the tree the set of consistent configurations that *reach*
it: all of them at the root; at a `BRPOS` child those of the parent whose square `o` has its centre
in the child's half-plane; at a `BRROWS` child those of the parent for which some row of `o` kept by
the child contains the pose of square `o` (for each configuration reaching the parent at least one
child qualifies, by the invariant). **Invariant:** for every node, every configuration reaching it and
every owner `i`, some row of `i` contains the pose of square `i`. It holds for the initial rows
(section 8 and 7.2) and is preserved by every record: `WCAP`/`WEMPTY` by (Wall), `CUT`/`KILL` by V
(section 5, using the invariant for owner `j`), `HALVE` by covering, `BCAP`/`BEMPTY` by the child's
definition, and `CAP` drops only enlarge regions (7.1). At a `DEAD` leaf some owner has no rows, so no
configuration reaches it; at an `OPEN` leaf the numbers written bound every row's region (section 4)
and its angles, hence every pose. Every configuration reaches at least one leaf (at each branch, at
least one child). ∎

Applied to the instances of the proof this gives Lemma 1 (capacity), the census exclusions and the
leaf boxes of the capture step in PROOF.md §§3.2, 5, 6.

## 11. Rejections the checker must make

Reject (non-zero exit, no `ACCEPT` line) if: the instance file is malformed or out of range; the
header's magic, version, `NO`, `LG` or windows differ from the checker's own; any varint is
non-canonical, longer than 10 bytes or overflows; any field is out of range (owner `>= NO`, row index
`>=` row count, `s`/`e`/drop index `>=` list length, `m > 3`, `d > 1`, coefficients beyond the
bounds of 3.1, `nd > 24`, a list leaving `[3, 24]`, `kb - ka < 2` in `HALVE`, ...); a record appears
where the grammar does not allow it; a `CUT`/`KILL` fails V (any undefined `sup` counts as failure);
a `WEMPTY`/`BEMPTY` emptiness test fails; `DEAD` while every owner has rows; `OPEN` while some owner
has none; `ABORT`; the trace ends before `END`, or `END`'s count or claim is wrong, or bytes follow
`END`; a resource limit of the checker is exceeded (it must check every array bound and every
allocation; all arithmetic must be overflow-free under the stated ranges).

## 12. Engine correspondence (for maintainers of `src/sqx.c`)

| record | emitted in | engine operation |
|---|---|---|
| `PUSH` | `main` (initial rows), `split_owner` | `owner_push` of a built row |
| `WCAP`/`WEMPTY` | `row_clip` via `row_wall` | wall clip of a row being built (`row_apply_cap` + `row_simplify`) |
| `CUT` | `cut_pair` | verified chord cut (`row_apply_cap` + `row_simplify`) |
| `KILL` | `propagate` | verified kill (`cut_pair` returned 2) |
| `HALVE` | `split_owner` | angle split; `pos` = index in the rebuilt list |
| `BRPOS`, `BCAP`, `BEMPTY`, `CLIPEND` | `solve` (`BRMODE = 1`) | position branching |
| `BRROWS` | `solve` (`choose_branch`) | row partition after `qsort` (not used by `proof/run_all.py`) |
| `DEAD`, `OPEN`, `ABORT`, `END` | `solve`, `settle`, `main` | |

Drop indices are the `best` indices removed by `row_simplify`, in order. With tracing off the engine
writes nothing and behaves exactly as before; with tracing on its decisions and output are identical
(`TRACE=-` moves the text output to stderr so that the trace can be piped).
