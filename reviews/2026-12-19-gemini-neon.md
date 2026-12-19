# Code & Proof Review: `s19-square-packing`

Repository reviewed: `https://github.com/migaelstrydom/s19-square-packing` (commit `ba3c10c`)

## Overall Assessment

Because this repository is a computer-assisted proof of $s(19) = 3 + 4\sqrt{2}/3$, this review focused primarily on the **soundness of the Trusted Computing Base (TCB)**: `check/sqcheck.c`, `proof/CERTIFICATE.md`, `proof/cells.py`, `proof/verify_upper.py`, `proof/endgame.py`, `proof/run_all.py`, and the recorded artifacts in `results/`.

**Bottom line:** The proof architecture is impressively clean and disciplined, and **no soundness-breaking bugs were found in the TCB**. Every integer range, rounding direction, weak-duality bound, symmetry map, reflection transform, contact-exclusion check, second-order interval jet derivative, and partition coverage check held up under line-by-line review and independent re-checks.

Several **real but non-soundness-breaking bugs and code-quality issues** were found and are listed below by severity.

---

## Findings

### 1. `results/MANIFEST.sha256` is broken on clean checkouts (Medium — reproducibility)
* `proof/manifest.sh` (lines 4–5) hashes everything under `results/` except `MANIFEST.sha256`, `*.pyc`, `*.trc`, and `.DS_Store`, while `.gitignore` (line 8) ignores `results/controls/fuzz_work/`.
* As a result, `results/MANIFEST.sha256` lists 10 scratch files from `results/controls/fuzz_work/` (`g.leaf`, `l_*.leaf`, `pos_*.txt`) that are not committed to the repository, causing `shasum -a 256 -c results/MANIFEST.sha256` to fail with 10 missing files on a clean clone.
* **Fix:** Exclude `results/controls/fuzz_work` in `proof/manifest.sh` (and clean up `fuzz_work` at the end of `proof/fuzz.py`, as `proof/controls.py` already does for `.trc` files).

### 2. `endgame.py` standalone CLI / default `x0max` bypasses the `LG` check (Medium — TCB footgun)
* In `proof/endgame.py` (lines 230–232), `leaf_test(sq, verbose=False, x0max=None)` defaults to `x0max = I(0.53)` when `x0max is None`, and the `__main__` CLI (lines 291–293) calls `leaf_test(sq)` without passing `x0max=x0max_of(leaf['LG'])`.
* **Not a soundness bug in the proof** because `proof/run_all.py` (line 166) explicitly passes `x0max=EG.x0max_of(lf['LG'])`. However, invoking `python proof/endgame.py <leaf>` directly on a leaf with $L_c > \sqrt{19} + 0.53$ would silently use an unsound `x0max` and skip the `Lc > L*` assertion.
* **Fix:** Make `x0max` required in `leaf_test` (remove the hardcoded `0.53` fallback) and pass `x0max=x0max_of(leaf['LG'])` in `__main__`.

### 3. `sqcheck.c`: `parse_int()` breaks its `|value| <= max` contract when `max < 9` (Low — masked by callers)
* In `check/sqcheck.c` (lines 585–588):
  ```c
  if (++nd > 19 || v > (max - (*s - '0')) / 10) return 0;
  ```
  When `max < (*s - '0')` (e.g., `inst_int(1, 3, "np")` on input `"9"`), `max - 9 = -6`, and C's truncating division `-6 / 10` yields `0`. Since `v == 0`, `v > 0` is false and `parse_int` returns `1` with `*out = 9 > max`.
* **Not a soundness bug** because every caller (`inst_int` at line 602 and `parse_windows` at line 647) immediately re-checks bounds, and `max <= 2^62` prevents overflow.
* **Fix:**
  ```c
  int d = *s - '0';
  if (++nd > 19 || d > max || v > (max - d) / 10) return 0;
  ```

### 4. `sqcheck.c`: minor input-parsing & helper edge cases (Low)
* **Trailing comma in `-r`:** `parse_windows()` (`check/sqcheck.c`, lines 639–650) silently accepts a trailing comma such as `-r "0:k:0:100,"` (advances past `','` and exits the `while (*p)` loop). Harmless since header windows are still verified, but worth rejecting (`if (*p == ',') { p++; if (!*p) fail(...); }`).
* **`isqrt(u128 N)` precondition:** `isqrt()` (`check/sqcheck.c`, lines 90–103) computes `(x + 1) * (x + 1)` which would overflow `u128` for `N >= 2^126`. Currently completely safe because `derive()` only calls it with `ee << 32 <= 2^77`, but worth an explicit range guard or comment.
* **Signed XOR in `rd_s()`:** `rd_s()` (`check/sqcheck.c`, lines 248–252) does `(i64)(u >> 1) ^ -(i64)(u & 1)`. Doing the XOR in unsigned (`(i64)((u >> 1) ^ -(u & 1))`) avoids bitwise operations on negative signed integers before C23.

### 5. Minor prose/code mismatch in `zero_face_identity()` (Low)
* `PROOF.md` (§6.3, lines 387–388) states that `zero_face_identity` verifies the identity *"for all options, sign patterns and symbolic constants"*. In `proof/endgame.py` (lines 190–192), it loops over `for sgn in (1, -1)` (the two uniform sign vectors, not all $2^9 = 512$).
* Mathematically this is still valid because at `a=b=e=g=t=u=v=0`, every `abssin` and `lever` multiplies by `sin(0) = 0`, and `sgn in (1, -1)` exercises both branches of `lever` (`xhi` and `xlo`). Updating the prose or noting why two sign patterns suffice would avoid confusion for an external reviewer.

### 6. Untrusted engine (`src/sqx.c`) & Python tooling hygiene (Low)
* `src/sqx.c`:
  * Unchecked `malloc`/`realloc`/`calloc` in `owner_push` (line 257), `owner_box` (line 312), `state_copy` (line 333), and `solve` (lines 363–367) (unlike `sqcheck.c`, which checks every allocation).
  * `hint[MAXO]` is `unsigned short` (lines 42, 194) while `MAXROWS` is `400000` (harmless wraparound since it is only a search hint, but inconsistent).
  * Dead empty `if (bl < 1e-13) { ... }` block in `row_simplify` (line 107).
  * `step_build` in `proof/run_all.py` (line 79) compiles `sqx.c` with `-w` even though it compiles cleanly under `-Wall -Wextra`.
* `proof/fuzz.py` (line 97): `range(1000 * ci, 1000 * ci + N)` overlaps seeds `1000..1199` between case 0 (`N=1200`) and case 1 (benign since cases differ, easily fixed with a larger stride).
* `proof/controls.py` (line 229): `contains(leaf, P)` returns a list of *violations* (so empty/falsy means contained), making line 255 (`all(contains(lf, P) ...)`) slightly inverted to read.
* Unclosed file handles (`open(...)` without `with`) appear across `run_all.py`, `endgame.py`, `verify_upper.py`, `controls.py`, and `fuzz.py`.
* Minor unused variables: `touching = 0` in `proof/verify_upper.py` (line 43) and `th13` in `proof/endgame.py` (line 252).

---

## TCB Verification Summary (What Was Checked & Confirmed)

| Component | Audit & Empirical Checks Performed | Verdict |
|---|---|---|
| `check/sqcheck.c` | Audited all integer formulas (`dir`, `R`, `W`, `sup`, `sup_below`, `check_V`, `is_empty_with`, `CAP`, `CUT`, `KILL`, `HALVE`, `BRPOS`, `BRROWS`, `write_leaf`, varints). Verified all intermediate bounds fit in `i64`/`i128`/`u128` without overflow and that soundness does not depend on CCW half-plane ordering. Compiled with `-Wall -Wextra -Wpedantic -Wshadow -Wconversion -fsanitize=undefined` (0 warnings) and ran UBSan on `cap_0` and `hard_25020287` (95,203 records) with 0 UB findings. Cross-checked `cap_0` against `check/refcheck.py`. | Sound (minor non-soundness parsing quirks noted above) |
| `proof/cells.py` | Verified `LG_star() > 2^32 L*`, `2 * S_FIX^2 < ONE^2` (interior diameter $< 1$), exact rational convexity/separation/area-sum tiling proof in `check_tiling()`, and exact $D_4$ action in `check_symmetry()`. | Sound |
| `proof/verify_upper.py` | Verified exact $\mathbb{Q}(\sqrt{2})$ arithmetic, sign test, square vertices, containment in $[0, L^*]^2$, and separating-axis disjointness on both `data/wainwright19.json` and `data/class_A_example.json`. | Sound |
| `proof/endgame.py` | Re-derived Chains P, Q, F and the linear combination $c_P p + c_F n - c_Q q = 0$ from scratch and matched every sign and term to `Gfun`. Verified 2nd-order jet AD (`D`, `dsin`, `dcos`, `dinv`), mean-value form (`Hbound`), 6-sector coverage (`SECT2`, `sectors_of`, `part`), `window()` angle wrap-around, `iatan()` enclosure, `T12`/`T5`/`T1` projections, `rho` reflection formulas, and `mpmath.iv` precision behavior. Re-ran `zero_face_identity()` and independently re-verified **all 39 captured leaves** (`min_slope = 0.023196`, matching recorded margins within `1e-12`). | Sound (fix default `x0max=0.53` footgun for CLI use) |
| `proof/run_all.py` & `results/` | Verified all $\binom{25}{6} = 177{,}100$ patterns reduce to exactly the 22,475 canonical masks in `results/census.json` (22,466 `ACCEPT INFEASIBLE`, 6 `OPEN` all closed `ACCEPT INFEASIBLE` in `results/hard.json`, 3 `DEFERRED`). Verified exact gap-free `[0, 2^23]` tiling of `s14` (and `s19` on all 5 splits) across `results/capture_{W,A,B}.json`, and confirmed all 121 `results/work/*.leaf` files match `*.leaf.engine` byte-for-byte. | Sound |

---

## Residual Trust / Open Recommendations

As `PROOF.md` (§8) candidly notes, the largest remaining piece of single-implementation trust is `proof/endgame.py` together with `mpmath.iv` (90-bit outward-rounded interval arithmetic) and `sympy`. The highest-leverage next step to strengthen confidence further would be an independent re-implementation of `endgame.py` using a different interval arithmetic library (e.g., Arb / `python-flint` or `MPFI`) — since all 121 checker leaf files are already saved in `results/work/`, that re-verification only takes a few seconds and requires no re-running of the search engine.
