# External reviews

Two AI code and proof reviews of commit `ba3c10c` (tag `v1.0`), by systems outside the Claude family.
They were run by Nicholas Pilkington ([@nickponline](https://github.com/nickponline)) at the request of
the repository's owner and are reproduced unedited: `2026-12-19-gpt-astra.md` (GPT Astra 6.3) and `2026-12-19-gemini-neon.md` (Gemini Neon).

Neither review found a flaw in the mathematical argument or a soundness defect in the trusted
programs as they were run. Both found real defects in robustness and reproducibility. All were
confirmed, and the fixes below were written by Claude. No reviewer has yet seen the fixes.

| finding | review | disposition |
|---|---|---|
| Python `-O` removes the `assert` checks, so an invalid packing can be reported as verified | Astra 1 | fixed: every Python file of the proof refuses to run when assertions are disabled |
| a checker crash was counted as a rejection by the controls and the fuzz test | Astra 2 | fixed: only exit code 2 with a `REJECT` line counts; anything else stops the run; the fuzz test requires the genuine certificate to be accepted first |
| the pipeline could hang when the checker stops early; a race in the timeout | Astra 3 | fixed: the engine is stopped when the checker closes the pipe; the timeout no longer fails on an already finished process |
| a failed `zstd` (with `CERT_STORE`) was ignored | Astra 4 | fixed: the run stops with an error |
| `results/MANIFEST.sha256` listed ten uncommitted scratch files | Astra 5, Neon 1 | fixed: scratch files are excluded and removed after the fuzz test; manifest regenerated |
| `endgame.py` run by hand used a default `x0max = 0.53` in place of the value derived from the container side | Neon 2 | fixed: the argument is required and the command line derives it from the leaf |
| `sqcheck.c`: `parse_int` could return a value above `max` when `max < 9` (callers re-check) | Neon 3 | fixed |
| `sqcheck.c`: trailing comma in `-r` accepted; `isqrt` range undocumented; signed XOR in `rd_s` | Neon 4 | fixed: comma rejected, range guarded, XOR done unsigned |
| `PROOF.md` said the zero-face identity is checked for all sign patterns; the code checks two | Neon 5 | text corrected, with the reason two suffice |
| engine compiled with `-w`; overlapping fuzz seeds | Neon 6 | fixed |
| engine: unchecked allocations, a narrow hint type, an empty block; unclosed file handles; unused variables; an inverted-looking helper in `controls.py` | Neon 6 | not changed: none affects a verdict, and the engine is left byte-for-byte as it was so that its certificates stay comparable |
| an independent implementation of the local inequality; a downloadable certificate archive; automated regression tests | both | not done |

After the fixes the whole pipeline, the controls and the fuzz test were rerun; `results/` is that run.
