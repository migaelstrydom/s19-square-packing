# s(19) = 3 + 4√2/3 — a computer-assisted proof

`s(n)` is the side of the smallest square that contains `n` unit squares with pairwise disjoint
interiors (any rotations allowed). Write

    L* = 3 + 4√2/3 = 4.885618083164…

**Theorem.** `s(19) = L*`.

The upper bound is Wainwright's packing of 1979. The lower bound — no packing of 19 unit squares in a
square of side `L < L*` — is proved below by a finite case analysis carried out by exact integer
arithmetic, followed by a rigorous local analysis around Wainwright's packing.

## 0. Status — read this first

* This is a **computer-assisted proof that has not been reviewed by any person outside this project and
  is not formalised.** Two AI systems of other families reviewed `v1.0`; their reports and the resulting
  fixes are in `reviews/`.
* **Certificates.** The search engine `src/sqx.c` is *not* trusted. Every run writes a certificate (a
  binary trace of every operation that changes its exact state, specified in
  [`proof/CERTIFICATE.md`](proof/CERTIFICATE.md)), which is piped into an independent checker
  `check/sqcheck.c` (≈ 800 lines of C, integers only, no floating point). The checker rebuilds the
  state from the instance file, re-derives every number and verifies every deduction itself; the
  verdicts recorded in `results/` are the checker's, and the leaf boxes used by the endgame are the
  checker's. The checker was written by a separate agent from `CERTIFICATE.md` alone, without seeing
  the engine (`proof/INDEPENDENCE.md`); all authors are AI agents.
* The **trusted base** is therefore: the checker `check/sqcheck.c` and its specification
  `proof/CERTIFICATE.md` (§10 states the theorem its acceptance implies), `proof/cells.py` (cells,
  instances, symmetry), `proof/endgame.py` (local analysis), `proof/verify_upper.py`, the glue in
  `proof/run_all.py` that records the checker's verdicts, and the arguments in this file; plus the C
  compiler, 128-bit integer arithmetic, Python's `fractions`, `mpmath`'s interval arithmetic and one
  `sympy` simplification.
* Prior work: squaremath.org lists a *reported* Lean 4 proof of the same statement by Oscar
  Fitzharding (repository `ofitzharding/sq19`, October 2026), which the site says had not been
  independently rebuilt. The overall strategy here (25 one-square cells → census of occupancy patterns →
  "capture" near Wainwright's packing → a three-chain local inequality) follows the outline of that
  proof as summarised on the site. The cells, the engine, the derivations and all code here were
  made independently, without using that repository's code or data. So this is an independent
  re-derivation along a known outline, not a new strategy.

## 1. Conventions

A *unit square* is a closed square of side 1. Its *angle* is the direction of one of its sides,
taken modulo 90°. Squares are *disjoint* if their interiors are. For an angle `x` put

    h(x) = (|cos x| + |sin x|) / 2 ,

the half-width of a unit square in a direction that makes angle `x` with its sides. Three elementary
facts are used throughout.

* **(Wall)** If a unit square with angle `θ` and centre `(x, y)` lies in `[x₀, x₀+L] × [y₀, y₀+L]`,
  then `x₀ + h(θ) ≤ x ≤ x₀ + L − h(θ)`, and the same for `y`.
* **(Separation)** If two unit squares `A`, `B` are disjoint, then some side line of one of them
  separates them: there are an *owner* `O ∈ {A, B}` (the other one is `O'`) and a side of `O` with outward
  unit normal `n` such that `n·(c_O' − c_O) ≥ 1/2 + h(∠(n) − θ_O')`. (Separating axis theorem for convex
  polygons.) We say that this side *separates* the pair.
* **(Disc)** Disjoint unit squares have centres at distance ≥ 1 (each contains the disc of radius 1/2
  about its centre).

Wainwright's packing `W` (exact coordinates in `data/wainwright19.json`), with the numbering used
everywhere below; `L = L*`:

| # | x | y | angle | | # | x | y | angle |
|---|---|---|---|---|---|---|---|---|
| 1 | 1/2 | L − 1/2 | 0° | | 11 | 3/2 + 3√2/2 | 5/2 + 2√2/3 | 45° |
| 2 | 3/2 | L − 1/2 | 0° | | 12 | 3/2 + √2 | 5/2 + 7√2/6 | 45° |
| 3 | 1/2 | L − 3/2 | 0° | | 13 | 2 + 2√2/3 | 2 + √2/2 | 45° |
| 4 | L − 1/2 | 1/2 | 0° | | 14 | 2 + √2/6 | 2 + √2 | 45° |
| 5 | L − 3/2 | 1/2 | 0° | | 15 | 1/2 | 1/2 | 0° |
| 6 | L − 5/2 | 1/2 | 0° | | 16 | 1/2 + 2√2/3 | 3/2 − √2/6 | 45° |
| 7 | L − 1/2 | 3/2 | 0° | | 17 | 1/2 + √2/6 | 3/2 + √2/3 | 45° |
| 8 | L − 3/2 | 3/2 | 0° | | 18 | 1 + 5√2/6 | 1 + 2√2/3 | 45° |
| 9 | L − 1/2 | 5/2 | 0° | | 19 | 1 + √2/3 | 1 + 7√2/6 | 45° |
| 10 | L − 1/2 | L − 1/2 | 0° | | | | | |

`W` is symmetric under the reflection `ρ(x, y) = (L − y, L − x)`, which acts on the squares as
`1↔1, 2↔3, 4↔4, 5↔7, 6↔9, 8↔8, 10↔15, 11↔16, 12↔17, 13↔18, 14↔19`.

## 2. Upper bound

`proof/verify_upper.py` checks with exact arithmetic in ℚ(√2) that the 19 squares of `W` lie in
`[0, L*]²` and that every pair is separated by one of the four directions `(1,0), (0,1), (1,1), (1,−1)`.
Hence `s(19) ≤ L*`.

## 3. Lower bound: set-up

Fix the fixed-point number

    Lc = 20983569888 / 2³² = 4.885618083178997…  >  L*        (checked with interval arithmetic)

and the *container* `K = [0, Lc]²`. Suppose a packing of 19 unit squares in a square of side `L < L*`
exists. Placing that square in a corner of `K` gives 19 disjoint unit squares in `K`. Sections 3–6
show that this forces `L ≥ L*` — a contradiction.

All centres lie in the *centre box* `[1/2, Lc − 1/2]²` (Wall).

### 3.1 The 25 cells

`proof/cells.py` defines 25 closed convex polygons ("cells") with vertices on the grid `2⁻³²ℤ`
(the picture is for orientation; `S = 0.707`, `C = 1/2 + 0.849`, `B₀ = 1/2 + (Lc − 1 − 3S)/2 ≈ 1.3823`):

* four *corner cells*: `[1/2, C]²` and its images;
* nine *interior cells*: the 3×3 block of `S × S` squares filling `[B₀, Lc − B₀]²`;
* twelve *band cells*, three per wall. For the bottom wall they partition
  `[C, Lc − C] × [1/2, B₀]` minus the two triangles above the diagonals of the little squares
  `[C, B₀]²` (and its mirror image) into two pentagons and a rectangle in the middle; the triangles
  belong to the neighbouring walls' pentagons.

The layout is invariant under the eight symmetries of `K`. Cells are indexed `5·row + col`,
`row, col ∈ {0..4}`, row 0 at the bottom.

**Checked exactly** (`Layout.check_tiling`, `check_symmetry`, rational arithmetic): every cell is a
convex polygon inside the centre box; any two cells are separated by a side line of one of them; the
areas add up to the area of the centre box — so the cells cover the centre box; and the eight symmetries
of `K` permute the cells exactly as the index permutations `MAPS` say.

### 3.2 Capacity one

**Lemma 1.** No cell contains the centres of two disjoint unit squares lying in `K`.

*Proof.* Interior cells have diameter `S√2 < 1` (the code asserts `2S² < 1` in integers), so (Disc)
applies. For a corner cell, a pentagon and a middle band cell (cells 0, 1, 2), the engine of
section 4 is run on the instance "two squares, both centres in this cell" and reports that no
configuration exists (`results/capacity.json`). Every other non-interior cell is the image of one of
these three under a symmetry of `K` (checked). ∎

### 3.3 Occupancy patterns

By Lemma 1 the 19 centres lie in 19 different cells (a centre on a common boundary is assigned to any
one of the cells containing it). So the packing determines a *pattern*: a set of 19 of the 25 cells,
together with a bijection between squares and occupied cells. There are C(25,6) = 177,100 patterns,
falling into 22,475 classes under the symmetry group of `K`. Applying a symmetry of `K` to the
packing, we may assume that its pattern is the chosen representative of its class. (After this the
small square of side `L` sits in *some* corner of `K`: `[x₀, x₀+L] × [y₀, y₀+L]` with
`x₀, y₀ ∈ {0, Lc − L}`. Since `L ≥ √19` by area, `0 ≤ x₀, y₀ ≤ Lc − √19 < 0.527`.)

It remains to show, for each of the 22,475 class representatives: **there is no packing of 19 unit
squares in `K` with one centre in each cell of the pattern, contained in a corner square of side `L < L*`.**

## 4. The exact engine (`src/sqx.c`) and its certificates

This section describes the *method*. Since the certificate was introduced, the logic below is applied
twice: by the engine, which searches (floating point steers it) and checks each step in integers, and
by the checker `check/sqcheck.c`, which replays the engine's certificate and accepts only steps it
verifies itself. Only the checker is trusted. The precise objects — the integer formulas for directions,
cores and wall offsets, the weak-duality bounds, the test (★), the branching rules and the theorem that
the checker's acceptance implies — are specified in [`proof/CERTIFICATE.md`](proof/CERTIFICATE.md).

An *instance* is a list of cells, one per square ("owner"). The engine maintains, for every owner
`i`, a finite list of *rows*. A row consists of

* an angle interval `[dir(k₁), dir(k₂)]`, where for integers `0 ≤ k ≤ 2²³` the direction `dir(k)` is
  `(2²², k)` for `k ≤ 2²²` and `(2²³ − k, 2²²)` otherwise (so `k ↦ ∠dir(k)` increases from 0° to 90°);
* a convex polygon `P`, stored exactly as a list of half-planes `a·X + b·Y ≤ q` with integer
  `a, b, q` (`X, Y` in units of `2⁻³²`).

**Invariant.** For every packing in `K` that is consistent with the instance (square `i` has its
centre in cell `i`, plus any angle restriction imposed at the start), and every owner `i`, some row of
owner `i` contains the *pose* of square `i`: angle (mod 90°) in the row's interval and centre in the
row's polygon.

Initially the rows of owner `i` are (cell `i`) × (eight angle intervals covering the allowed window,
by default all of `[0°, 90°]`), so the invariant holds. Every later operation preserves it:

1. **Wall clip.** For a row with angle interval `I`, the engine computes an integer
   `Wr ≤ 2³²·min_{θ∈I} (cos θ + sin θ)/2` (the minimum is at an endpoint since `cos + sin` is concave on
   `[0°, 90°]`; rounding is downward) and intersects the polygon with `Wr ≤ X, Y ≤ 2³²Lc − Wr`. Valid by (Wall).
2. **Angle split.** A row is replaced by two rows with the two halves of its interval and the same
   polygon (then wall-clipped).
3. **Cut / kill.** Each row has a *core*: an integer direction `u` inside the row's interval and an
   integer `R` with `R·(u·e + |u×e|) ≤ 2³²·|u|²·|e|/2` for both end directions `e` of the interval
   (rounded so the inequality is certain). *Lemma A:* then a unit square with centre `c` and any angle
   in the interval contains the square `core(c) = {p : |(p−c)·u| ≤ R, |(p−c)·u⊥| ≤ R}` (units `2⁻³²`
   scaled by `|u|`). Indeed a square of half-side `r` tilted by `δ` against a unit square with the
   same centre is contained in it iff `r(cos δ + |sin δ|) ≤ 1/2`; the left side is largest at an end of
   the interval since `|δ| ≤ 45°`.

   Let `A` be a row of owner `i`, `j ≠ i` another owner, and `Q` a polygon. Suppose that for **every**
   row `B` of `j` and every one of the eight side normals `n` of the two cores

       sup_{b ∈ P_B} n·b + sup_{a ∈ Q} (−n)·a  <  supp_{core A}(n) + supp_{core B}(n).          (★)

   Then for every `a ∈ Q` and every pose of `j` in any of its rows the two cores overlap in an interior
   point (no side line of either core separates them), hence so do the two squares. By the invariant
   for `j`, no consistent packing has square `i` with angle in `A`'s interval and centre in `Q`. The
   engine then removes `Q` from `A`'s polygon: either `Q ⊇ P_A` (the row is deleted), or `Q` is the
   part of `P_A` beyond a chord and the chord's half-plane is added to `P_A`.

   The suprema in (★) are bounded from above by weak duality: if `n = λ₁n₁ + λ₂n₂` with `λ₁, λ₂ ≥ 0`
   for two of the polygon's half-planes `nᵢ·x ≤ qᵢ`, then `sup n·x ≤ λ₁q₁ + λ₂q₂`; this is evaluated in
   128-bit integers and rounded up. Core supports are rounded down. So (★) is decided by integer
   arithmetic alone. *Floating point is used only to guess which chord to try and which pair of
   half-planes to use; a wrong guess can only make a verification fail, never succeed wrongly.*
4. **Dropping half-planes.** To keep polygons small the engine sometimes removes a half-plane from a
   polygon's list. That only enlarges the polygon. (A stored polygon may even become unbounded this
   way; throughout, a row's polygon means its intersection with `K`, and where a bound cannot be
   computed the engine substitutes a trivial one that holds for every centre in `K`.)
5. **Branching** (used in step "hard" below; the capacity step would fall back to it, which was not needed). A node is split into two children by a line
   `X = m` or `Y = m` through one owner's polygons; each child keeps every row intersected with its
   half-plane (or a superset). Every consistent packing satisfies the invariant in at least one child.

If some owner runs out of rows, no consistent packing exists for the node. The engine (and the checker) reports
`INFEASIBLE` only if this happens at every leaf of its search tree. Otherwise it reports `OPEN` and
(`LEAFDUMP`) writes, for each owner, integers bounding `x`, `y`, `x+y`, `x−y` over all its rows
(outward-rounded by the same weak-duality bound) and the range of `k` covered by its rows, together
with the largest gap in that range. By the invariant these *leaf boxes* contain the poses of all
consistent packings. The leaf boxes used in section 6 are the ones the **checker** computes from its own
replayed state (`CERTIFICATE.md` §9); in the run in `results/` they coincide byte for byte with the
engine's (kept as `results/work/*.leaf.engine` for comparison).

**Certificate and checker.** With `TRACE=-` the engine writes a binary record for every operation that
changes its exact state: wall clips (`WCAP`/`WEMPTY`), cuts with the chord's integer half-plane and the
half-planes dropped afterwards (`CUT`), kills (`KILL`), angle splits (`HALVE`), position and row
branching with the clip batches of the children (`BRPOS`, `BCAP`, `BEMPTY`, `BRROWS`), leaves
(`DEAD`, `OPEN`), and a final record count. The checker reads the instance file and the angle windows
itself, builds the initial rows itself (so their coverage is by construction), computes cores and wall
offsets itself, and for every cut or kill evaluates (★) against **every** current row of the other
owner, with its own support bounds (the minimum over all cyclically adjacent pairs of half-planes, never
weaker than the engine's). The trace only says *what* to try; anything malformed, unverifiable,
truncated or inconsistent is rejected. Tracing does not change the engine's behaviour (identical
`RESULT` lines and leaf dumps with and without it).

## 5. The census (`results/census.json`, `results/hard.json`)

The engine is run on all class representatives except the three classes of section 6.

| step | classes | outcome |
|---|---|---|
| propagation only (no branching) | 22,466 | `INFEASIBLE` |
| position branching | 6 (left `OPEN` by the first step) | `INFEASIBLE` (one split, both children infeasible, in every case) |
| deferred to section 6 | 3 | classes `W`, `A`, `B` |

The three deferred classes are: `W`, the pattern of Wainwright's packing (cells
`{1:20, 2:21, 3:15, 4:4, 5:3, 6:2, 7:9, 8:8, 9:14, 10:24, 11:19, 12:23, 13:13, 14:17, 15:0, 16:1, 17:5, 18:7, 19:11}`
for the squares of `W`); `A`, the same with square 12 in cell 22 instead of 23; and `B`, the same as
`W` with squares 16, 17 in cells 5, 10 instead of 1, 5. Wainwright's packing is not rigid: square 12
rattles, squares 14 and 11 can slide along their sides, and likewise their mirror images, so it is one
member of a continuum of optimal packings. Class `A` contains packings of side exactly `L*`
(`data/class_A_example.json`, verified exactly by `proof/verify_upper.py`: square 14 slid by
(−11/200, −11/200) and square 12 moved into cell 22), so no method can exclude it. For class `B` no
packing of side `L*` is known; the engine just cannot exclude it at `Lc`.

## 6. The three remaining classes

### 6.1 Capture

Let `cls ∈ {W, A, B}` and take the instance in the orientation in which the squares sit in the cells
listed above ("role `s`" = the owner of the cell listed for square `s`). The window `[0, 2²³]` of the
angle parameter `k` of **role 14** is cut into 17 pieces with common endpoints (cut points near
30°, 32°, …, 60°; exact `k` values in `results/capture_*.json`). For each piece the engine is run with
role 14 restricted to that piece (propagation only). The outcome is `INFEASIBLE`, or a leaf.
A leaf is *closed* if the endgame test of 6.2–6.4 succeeds for it, in one of two ways:

* **id**: for the roles 1, 2, 5, 8, 10, 11, 13, 14;
* **ρ**: for the mirror image of the leaf under `(x, y) ↦ (Lc − y, Lc − x)`, in which the roles
  1, 3, 7, 8, 15, 16, 18, 19 play the parts of 1, 2, 5, 8, 10, 11, 13, 14 (centre boxes are reflected, angle
  deviations change sign).

If neither succeeds, the piece is cut further by the angle of **role 19** (14 pieces covering
`[0, 2²³]`), and each sub-piece must be `INFEASIBLE` or closed.

| class | pieces | `INFEASIBLE` | closed by endgame (id / ρ) | split | smallest slope margin |
|---|---|---|---|---|---|
| `W` (29011711) | 73 | 44 | 5 / 20 | 4 | 0.0232 |
| `A` (24832959) | 17 | 12 | 5 / 0 | 0 | 0.0233 |
| `B` (24899259) | 31 | 21 | 3 / 6 | 1 | 0.0267 |

Every node is `INFEASIBLE` or closed. A closed leaf gives `L ≥ L*` (Theorem E below, applied to the
packing or to its mirror image), contradicting `L < L*`. With section 5 this proves the Theorem.

Geometrically: either the contact chains through {11, 13, 14} and 1, 2, 5, 8, 10 are tight (case id), or
their mirror images through {16, 18, 19} and 1, 3, 7, 8, 15 are (case ρ); the engine alone cannot decide
which. Tight does not mean pinned: squares 14 and 11 can still slide along their sides, which is why
the endgame uses only bounds `T₅, T₁` on those slides and never the positions themselves.

### 6.2 The endgame inequality

Let `Q = o + [0, L]²`, `o = (x₀, y₀)`, contain eight disjoint unit squares labelled
1, 2, 5, 8, 10, 11, 13, 14 with centres `c₁ = (x₁, y₁), …` and angles (representatives)

    θ₁ = a,  θ₂ = b,  θ₅ = e,  θ₈ = g,  θ₁₀ = t,   θ₁₃ = 45° + α,  θ₁₄ = 45° + α + u,  θ₁₁ = 45° + α + v .

For a square with angle `θ`, *side k* (k = 0, 1, 2, 3) is the side with outward normal at angle
`θ + 90°·k`. Assume:

**(C) Contact types.** Each of the following pairs can only be separated by the sides listed
(owner:side) — every other side of either square does not separate the pair:

| pair | listed sides | picture in `W` |
|---|---|---|
| 1, 2 | 1:0, 2:2 | 2 is to the right of 1 |
| 2, 14 | 14:1 | a corner of 2 on the upper-left side of 14 |
| 14, 13 | 14:3, 13:1 | side to side |
| 13, 11 | 13:0, 11:2 | side to side |
| 11, 10 | 11:0 | a corner of 10 on the upper-right side of 11 |
| 8, 13 | 8:1 | the bottom corner of 13 on the top side of 8 |
| 5, 8 | 5:1, 8:3 | 8 on top of 5 |

**(B) Bounds.** Numbers `T₁₂, T₅, T₁ ≥ 0` and `X₅⁻ ≤ X₅⁺`, `X₈⁻ ≤ X₈⁺` with

    |τ(a)·(c₂−c₁)| ≤ T₁₂ and |τ(b)·(c₂−c₁)| ≤ T₁₂,   τ(z) = (−sin z, cos z);
    |(cos θ₁₃, sin θ₁₃)·(c₁₃−c₁₄)| ≤ T₅;    |(−sin θ₁₃, cos θ₁₃)·(c₁₁−c₁₃)| ≤ T₁;
    X₅⁻ ≤ x₅ − x₀ ≤ X₅⁺;    X₈⁻ ≤ x₈ − x₀ ≤ X₈⁺ .

**(S) Small angles.** `a, b, e, g, t, α, u, v` have absolute value below 0.35 rad (so the cosine of each
of them is positive, and `sin z` has the sign of `z` for each of them and their differences), and the
quantities `c_P, c_F, c_Q, sin ψ, cos ψ, sin ω, cos ω, M` defined below are positive.

Put `ψ = θ₁₄ = 45° + α + u`, `ω = θ₁₁ = 45° + α + v`, and

    p = (sin ψ, −cos ψ),   n = (−sin g, cos g),   q = (cos ω, sin ω).

In what follows `h̃(x) = (cos x + |sin x|)/2`, and we use the two bounds, valid for all `x`,

    h(x) ≥ h̃(x),        h(45° + x) ≥ (cos(45°+x) + sin(45°+x))/2 = cos(x)/√2 .

`h` has period 90°. Replacing `h` by a lower bound keeps (Separation) valid. The outward normals of the
listed sides are: 1:0 `(cos a, sin a)`; 2:2 `−(cos b, sin b)`; 14:1 `−p`; 14:3 `p`;
13:1 `−p′` with `p′ = (sin θ₁₃, −cos θ₁₃)`; 13:0 `q′ = (cos θ₁₃, sin θ₁₃)`; 11:2 `−q`; 11:0 `q`; 8:1 `n`;
8:3 `−n`; 5:1 `(−sin e, cos e)`.

**Chain P** (left wall → 1 → 2 → 14 → 13, and top wall → 2).
*1–2.* If 1:0 separates: `(cos a, sin a)·(c₂−c₁) ≥ K₁₂ := 1/2 + h̃(b−a)`; writing
`(1,0) = cos a·(cos a, sin a) − sin a·τ(a)` gives `x₂ − x₁ ≥ cos a·K₁₂ − |sin a|·T₁₂`. If 2:2 separates, the
same with `b` in place of `a`. So `x₂ − x₁ ≥ S₁₂`, where

    S₁₂ = cos a·K₁₂ − |sin a|·T₁₂   (option 1:0)      or      S₁₂ = cos b·K₁₂ − |sin b|·T₁₂   (option 2:2).

With (Wall) for square 1: `x₂ − x₀ ≥ X₂ := h̃(a) + S₁₂`. (Wall) for square 2 at the top: `y₂ − y₀ ≤ L − h̃(b)`.
*2–14.* Side 14:1 has outward normal `−p`: `p·(c₁₄ − c₂) ≥ 1/2 + cos(α+u−b)/√2`.
*14–13.* If 14:3 separates (outward normal `p`): `p·(c₁₃−c₁₄) ≥ 1/2 + h̃(u)`. If 13:1 separates: with
`p′ = (sin θ₁₃, −cos θ₁₃)`, `p′·(c₁₃−c₁₄) ≥ 1/2 + h̃(u)`, and `p = cos u·p′ + sin u·(cos θ₁₃, sin θ₁₃)`
gives `p·(c₁₃−c₁₄) ≥ cos u·(1/2 + h̃(u)) − |sin u|·T₅ =: S₅`. As `S₅ ≤ 1/2 + h̃(u)`, in both cases
`p·(c₁₃−c₁₄) ≥ S₅`, where `S₅ = cos u(1+cos u)/2 + |sin u|(cos u/2 − T₅)`.
Adding up, with `sin ψ, cos ψ > 0`:

    p·(c₁₃ − o) ≥ P₀ − cos ψ·L,
    P₀ = sin ψ·X₂ + cos ψ·h̃(b) + 1/2 + cos(α+u−b)/√2 + S₅ .                                   (P)

**Chain Q** (13 → 11 → 10 → right and top walls).
*13–11.* If 11:2 separates (outward normal `−q`): `q·(c₁₁−c₁₃) ≥ 1/2 + h̃(v)`. If 13:0 separates:
`q′·(c₁₁−c₁₃) ≥ 1/2 + h̃(v)`, and `q = cos v·q′ + sin v·(−sin θ₁₃, cos θ₁₃)` gives
`q·(c₁₁−c₁₃) ≥ cos v·(1/2 + h̃(v)) − |sin v|·T₁ =: S₁`, i.e. `S₁ = cos v(1+cos v)/2 + |sin v|(cos v/2 − T₁)`.
As `T₁ ≥ 0` and `0 < cos v ≤ 1`, `S₁ ≤ 1/2 + h̃(v)`; so `q·(c₁₁−c₁₃) ≥ S₁` in both cases.
*11–10.* Side 11:0 has outward normal `q`: `q·(c₁₀−c₁₁) ≥ 1/2 + h(ω − t) ≥ 1/2 + cos(α+v−t)/√2`.
*Walls.* `x₁₀ − x₀ ≤ L − h̃(t)` and `y₁₀ − y₀ ≤ L − h̃(t)`, so with `cos ω, sin ω > 0`:
`q·(c₁₀ − o) ≤ (cos ω + sin ω)(L − h̃(t))`. Hence

    q·(c₁₃ − o) ≤ (cos ω + sin ω)(L − H_t) − Q₀,     H_t = h̃(t),   Q₀ = 1/2 + cos(α+v−t)/√2 + S₁ .      (Q)

**Chain F** (bottom wall → 5 → 8 → 13). Side 8:1 has outward normal `n`:
`n·(c₁₃−c₈) ≥ F₃ := 1/2 + cos(g−α)/√2`. Put `K₅₈ = 1/2 + h̃(g−e)` and `H_e = h̃(e)`; (Wall) gives
`y₅ − y₀ ≥ H_e`.
*Option 8:3* (outward normal `−n`): `n·(c₈−c₅) ≥ K₅₈`, so
`n·(c₈−o) ≥ −sin g·(x₅−x₀) + cos g·H_e + K₅₈`, and

    F_v = −max(sin g·X₅⁻, sin g·X₅⁺) + cos g·H_e + K₅₈ + F₃ .

*Option 5:1* (outward normal `(−sin e, cos e)`): `−sin e·(x₈−x₅) + cos e·(y₈−y₅) ≥ K₅₈`. Solving for
`y₈ − y₅` (as `cos e > 0`) and substituting into `n·(c₈−o) = −sin g (x₈−x₀) + cos g (y₈−y₀)`:

    n·(c₈−o) ≥ cos g·H_e + (cos g/cos e)·(K₅₈ − sin e·(x₅−x₀)) − (sin(g−e)/cos e)·(x₈−x₀),
    F_v = cos g·H_e + (cos g/cos e)·(K₅₈ − max(sin e·X₅⁻, sin e·X₅⁺)) − max(sin(g−e)·X₈⁻, sin(g−e)·X₈⁺)/cos e + F₃ .

In both options

    n·(c₁₃ − o) ≥ F_v .                                                                          (F)

**Combination.** With

    c_P = cos(ω − g) = sin(45° + g − α − v),   c_F = cos(v − u),   c_Q = sin(ψ − g) = sin(135° + g − α − u)

one checks `c_P·p + c_F·n − c_Q·q = 0`: with `×` the planar cross product, `p×n = sin(ψ−g) = c_Q`,
`q×n = cos(ω−g) = c_P`, `q×p = −cos(v−u) = −c_F`, and for any three plane vectors
`(q×n)·p + (p×q)·n − (p×n)·q = 0`. Multiplying (P), (F), (Q)
by `c_P, c_F, c_Q > 0` and adding:

    L·M ≥ N,     M = c_P·cos ψ + c_Q·(cos ω + sin ω),     N = c_P·P₀ + c_F·F_v + c_Q·((cos ω + sin ω)·H_t + Q₀).

**Theorem E.** Under (C), (B), (S): `L ≥ N/M` for at least one of the four combinations of options
(1:0 or 2:2 in `S₁₂`; 8:3 or 5:1 in `F_v`). In particular, if

    G := N − L*·M ≥ 0    for all four option combinations,

then `L ≥ L*`.

At Wainwright's packing (all eight variables zero) `M = 3/2`, `N = (3/2)L*`, `G = 0`: the inequality is
sharp, which is why the remaining analysis has to be exact to first order.

### 6.3 G ≥ 0 near Wainwright's packing

`G` is a function of `(a, b, e, g, t, α, u, v)`, of the option pair and of the constants in (B). It is
real-analytic except across the hypersurfaces where one of the nine *kink arguments*
`a, b, b−a; e, g, g−e; t; u; v` vanishes (they occur inside `|sin(·)|` or `max(sin(·)X⁻, sin(·)X⁺)`).

**Zero face.** For `a = b = e = g = t = u = v = 0` every kink term vanishes, the options and the constants
(B) drop out, and with `c = cos α`, `s = sin α`:

    X₂ = 3/2,  S₅ = S₁ = 1,  H_t = 1/2,  F_v = 2 + c/√2,  Q₀ = 3/2 + c/√2,  P₀ = (3c + s)/√2 + 3/2,
    c_P = (c − s)/√2,  c_Q = (c + s)/√2,  c_F = 1,  cos ψ = (c − s)/√2,  cos ω + sin ω = √2·c,

    M = 1/2 + c²,        N = 3c² + 2√2·c + 3/2,
    G(0, α) = N − L*·M = (2√2/3)·(1 − c)(2c − 1) .

So `M > 0` and `G(0, α) ≥ 0` whenever `cos α ≥ 1/2`. The formulas for `M` and `N` are proved symbolically
*for the function `Gfun` that the interval test evaluates* (`endgame.zero_face_identity` runs the same
code on `sympy` expressions, for all four options, symbolic constants and the two uniform sign patterns; these suffice, because on
the zero face every sign-dependent term carries a factor `sin 0 = 0` and the two patterns exercise both
branches of the lever terms); the last equality
is a two-line polynomial identity in `c` (also checked there). (This is the one direction in which the bound is flat to first order:
rotating the cluster {11, 13, 14} rigidly by `α` costs only `N/M − L* ≈ 0.31 α²`.)

**Monotone path.** Group the other variables into blocks, in this order:
`(e, g)`, `(a, b)`, `t`, `u`, `v`. Go from `(0, α)` to a given point by moving one block at a time along
a straight segment from the origin of that block to its final value, later blocks still being 0.
Each kink argument belongs to one block, and along a segment through the origin of a block the signs
of that block's kink arguments are constant; so along each segment `G` is smooth, and its derivative is
`λ₁·∂_{r₁}G + λ₂·∂_{r₂}G` with `λ₁, λ₂ ≥ 0`, where `r₁, r₂` are the two extreme rays of the *sector* of the
block containing the segment (for a pair `(x, y)` the six sectors cut out by `x = 0`, `y = 0`, `y = x`;
for a single variable the two half-lines). Hence `G ≥ 0` at the end point provided that

> for every option pair, every block, every sector of that block, both rays `r` of the sector, and
> every sign pattern of the earlier blocks: `∂_r G_σ ≥ 0` on the region {current block in the part of
> hull(box ∪ 0) with the sector's signs; earlier blocks in the parts of the box with their signs; later
> blocks 0; `α` in its window},

where `G_σ` is the analytic function obtained by resolving the kinks with the sign pattern `σ`.

`endgame.check_G` verifies this with interval arithmetic (`mpmath.iv`, 90 bits): `G_σ` is
evaluated on second-order jets (value, derivative along `r`, gradient, gradient of that derivative),
and the lower bound of `∂_r G_σ` over a region is taken from the mean-value form
`H(x) ∈ H(m) + Σ_j ∂_jH(region)·(x_j − m_j)`. The regions used in the code are coordinate boxes that
contain the regions above (they are cut by the signs of the coordinates only, not by the sign of
`y − x`; `G_σ` is analytic on all of them).

The positivity conditions (S) are checked on every region. In particular they are checked on the regions
of the last block `v`, whose union over all sign patterns contains the whole box of the leaf; so (S)
holds at every point of the leaf, as Theorem E requires. The bound `0.35` on the angles is checked
directly.

The smallest lower bound found over all leaves is the "slope margin" in the table of 6.1. The weakest
direction is `g > 0` (square 8 tilting, so that the corner of 13 slides towards the end of its top
side): at `W` the slope is `0.5 − (x₈ − x₁₃) ≈ 0.057` minus a small contribution of the `x`-ranges, and it
changes with the cluster rotation roughly like `0.053 + 0.94 α`. So `G ≥ 0` does **not** hold on an
arbitrary neighbourhood of `W` with these constants; it is proved, and needed, only on the leaf boxes,
where `|α| ≲ 0.03`.

### 6.4 From a leaf to (C), (B), (S)

For a leaf, `endgame.leaf_test` takes for each of the eight roles the intervals for `x, y, x+y, x−y`
and the angle window (converted from the `k`-range by a verified enclosure of `arctan`), and

* proves (C): for each pair and each of the eight sides, an interval upper bound of `n·(c_O′ − c_O)` is
  compared with a lower bound of `1/2 + h(·)`; every side that is not excluded this way must be listed;
* computes `T₁₂, T₅, T₁` as interval upper bounds (using the bounds on `x ± y` for the tilted squares)
  and `X₅^±, X₈^±` from the `x`-ranges, widened downward by `Lc − √19` to cover every possible position
  `x₀ ∈ [0, Lc − √19]` of the small square inside `K` (`y₀` cancels out of all three chains);
* runs `check_G` on the box of the eight angle variables.

For case ρ the same is done for the reflected data; the reflected packing lies in the reflected small
square, which is again inside `K`.

## 7. Reproducing

    python3 -m venv .venv && .venv/bin/pip install -r requirements.txt   # numpy/scipy only for explore/
    .venv/bin/python proof/run_all.py                                 # ≈ 20 minutes on 9 cores
    .venv/bin/python proof/controls.py                                # mutated certificates must be rejected (≈ 5 min)

Every engine run is piped through the checker (`engine | sqcheck`); the certificates are not stored by
default (`CERT_STORE=dir` stores each one zstd-compressed). Steps and outputs (all in `results/`):
`checks.json` (layout, identity, upper bound), `capacity.json` (Lemma 1), `census.json` (per class: the
checker's verdict, time, the engine's `RESULT` line, and the certificate's SHA-256, record count, byte
size and the CPU times of engine and checker), `hard.json`, `capture_{W,A,B}.json` (every node:
`k`-windows, outcome, engine statistics, certificate data, slope margin), `certificates.json` (totals per
step), `controls/` (the controls), `MANIFEST.sha256` (hashes of sources and results). `results/work/` keeps the leaf dumps (the
checker's `*.leaf`, the engine's `*.leaf.engine`).

The run in `results/` (Apple M-series, 9 workers):

| step | runs | certificate records | certificate size | engine CPU | checker CPU |
|---|---|---|---|---|---|
| capacity | 3 | 2,319 | 14 kB | 0 s | 0 s |
| census | 22,472 | 267,483,982 | 4.24 GB | 3,786 s | 541 s |
| hard | 6 | 514,633 | 7.9 MB | 31 s | 3 s |
| capture (W, A, B) | 121 | 16,621,683 | 247 MB | 1,471 s | 162 s |
| **total** | 22,602 | 284,622,617 | 4.50 GB | 5,288 s | 706 s |

All verdicts, engine statistics, capture tallies and slope margins are identical to those of the last run
made before certificates were introduced (not included here). The run in `results/` was made with the code of this revision, from an empty `results/`
directory; it reproduced every certificate of the earlier certified runs (including that of `v1.0`) byte for
byte (identical SHA-256 values). With `zstd -3` the certificates shrink to about 45–70% of their size (census samples ≈ 68%), i.e. roughly 3 GB in total.

**Second platform.** The whole pipeline and the controls were also run on Linux x86-64 (gcc 12.2.0, Python 3.12,
4 cores; record in `results/linux-x86_64/`). It ends with `ALL STEPS PASSED` and the same outcome: 22,466 / 6 / 3 in the
census, the same six classes closed by the hard step, and the same tallies for `W`, `A`, `B` (44/25/4, 12/5, 21/9/1).
The certificates differ from those of the Mac run (284,620,692 records instead of 284,622,617), as expected from
the remark below, and the checker accepted all of them. That machine is about nine times slower per core
(engine 46,133 CPU-s, checker 6,362 CPU-s). The first attempt there stopped in the census because two runs hit a
30-minute wall-clock limit, which has since been removed (`CENSUS_TIMEOUT` in `proof/run_all.py`).

The engine is deterministic for a given compiler and platform. Floating point steers its search, so
another platform may produce a *different* certificate (and in principle leave a different set of
classes for the "hard" step); that does not matter for soundness, since only certificates the checker
accepts count, and the checker uses no floating point. To compare with the certificates of this run,
use the SHA-256 values in the result files.

## 8. What is and is not established

Established, *if the trusted base of section 0 is correct*: `s(19) = 3 + 4√2/3`.

Evidence for correctness beyond the arguments above:

* the checker accepted every certificate of the run and agrees with the engine on every verdict and,
  byte for byte, on every leaf dump; a slow Python reference checker (`check/refcheck.py`, by the
  specification's author) accepted sample certificates with identical leaf dumps;
* **controls** (`proof/controls.py`, results in `results/controls/`): mutated certificates are rejected,
  at the mutated record — every cut of a capacity certificate and 40 random cuts of a census certificate
  shifted inward by 1% of the row's width; cuts verified against the wrong owner; kills of live rows;
  truncated certificates completed with a false claim of infeasibility; branches whose children do not
  cover the parent; deleted records; bit flips, trailing bytes, wrong instance or windows, an aborted
  run. (A deletion or bit flip that only weakens the state and still verifies yields another valid
  certificate and is accepted; the controls report these.) Positive controls: on Wainwright's pattern
  and on class `A` with angle windows containing the known packings, the pipeline never reports
  `INFEASIBLE`, and the checker's leaf boxes contain the exact packings;

* **fuzz control** (`proof/fuzz.py`, `results/controls/fuzz.json`): 2,600 randomly corrupted certificates of
  three windows that contain a known packing; the checker never accepted one as `INFEASIBLE`, and every
  one it accepted as `OPEN` still had the exact packing inside its leaf boxes. Random corruption is not an
  adversary, so this supports the checker's soundness without proving it;
* feasible instances were never reported `INFEASIBLE` in testing (patterns at `L = 5.0, 5.1`; the
  class of `W` at `Lc`), and with a known packing supplied as a witness the engine's rows always kept
  the witness;
* the inequality `L ≥ N/M` was compared with a linear-programming computation of the true minimum of
  `L` for the same eight squares with fixed angles at several hundred random points (it never exceeded it);
* at `L = 4.88` the same engine excludes all classes outright (no local analysis needed), which is
  consistent with the value of `L*`.

Not done: review of the checker, of `CERTIFICATE.md` and of section 6 by people outside this project;
formal verification (of the checker, or of the endgame); a re-implementation of the endgame
(`proof/endgame.py` is still trusted as written). `explore/` contains the exploratory scripts that led
here; they are not part of the proof.
