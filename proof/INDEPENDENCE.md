# Who wrote what, and from what

The point of the certificate is that the checker does not inherit the engine's mistakes. This file
records how independent the pieces really are. All authors are instances of the same AI model family
(Claude), working in separate sessions/contexts with the reading restrictions stated below. That is a
weaker form of independence than two human teams; it is what was available.

| piece | author | read while writing |
|---|---|---|
| `src/sqx.c` (engine, incl. trace emission) | the engine's author (earlier sessions); trace emission added by the certificate author | — |
| `proof/CERTIFICATE.md` (specification) | certificate author (an agent that had read `src/sqx.c`) | `src/sqx.c`, `PROOF.md`, `proof/run_all.py`, `proof/endgame.py` |
| `check/sqcheck.c` (**the checker of record**) | a separate sub-agent (Claude Opus), started fresh | **only** `proof/CERTIFICATE.md`, `PROOF.md` §§0–4, `README.md`, and sample instances / traces / engine text outputs / one engine leaf dump. It was instructed not to open `src/`, `check/refcheck.py`, `proof/trace_tool.py`, `proof/run_all.py`, `explore/` or other scratch files, and reports that it did not. |
| `check/refcheck.py` (slow Python reference checker) | certificate author, from `CERTIFICATE.md` | (had read `src/sqx.c`; not independent of the engine; used only to validate the specification and for differential tests) |
| `proof/trace_tool.py`, `proof/controls.py`, the `run_all.py` integration | certificate author | — |

What independence does and does not buy:

* The checker shares no code with the engine and was written without seeing it. Its derived integers
  (core `R`, wall offset `W`, directions) are computed from the formulas in `CERTIFICATE.md` §3.2,
  which the certificate author transcribed from the engine and justified there; a mistake in that
  justification would be shared. These formulas are short and are re-derived in `CERTIFICATE.md`
  from Lemma A and (Wall) of `PROOF.md`.
* The specification itself was written by someone who had read the engine. A reviewer should read
  `CERTIFICATE.md` §§3–5 and §10 against `PROOF.md` §§1–4 independently of any code.
* The checker author reported no spec errors; the ambiguities it resolved are listed below.
  Every genuine sample trace was accepted, and its leaf dump was byte-identical to the engine's.

Ambiguities reported by the checker author and how they were resolved (spec unchanged unless noted):
1. §8, init-time DEAD: read as "exactly one DEAD record, then END".
2. §7.1: "length >= 4" is checked against the current length before each deletion.
3. §7.4: BRROWS needs `n >= 2` (implied by `1 <= half <= n-1`); BRPOS on an owner with no rows is allowed.
4. §9: bounds are taken over the list alone (no intersection with `K` beyond the stated trivial fallbacks).
5. §1.1: instance tokens are optional `-` plus decimal digits; the instance file is limited to 64 KiB.
6. §1.2: a window for an owner `>= NO` is rejected.
7. `STATS records=` excludes `END`, i.e. equals `END`'s count.

Later changes to the checker. After the external reviews of `v1.0` (`reviews/`), the engine's author
made four small edits to `check/sqcheck.c`, all in input parsing and helpers and none in a geometric
test: `parse_int` now rejects a digit above `max`, a trailing comma in `-r` is rejected, `isqrt`
guards its range, and `rd_s` does its XOR on unsigned values.
