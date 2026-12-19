# Credits, prior work and AI assistance

## People

* **Migael Strydom** posed the problem to the AI system, directed the work, provided the machine it ran on
  and published this repository. Migael Strydom did not write the mathematics or the code, and has not
  checked either independently.

* **Nicholas Pilkington** ran the two external AI reviews of `v1.0` (see `reviews/`).

No other person has contributed to this work, and no person has reviewed or verified it.

## AI assistance

Everything in this repository was produced by AI systems of the **Claude** family (Anthropic), run in
Claude Code in December 2026: the mathematical argument, the programs, the certificate format, the
checker, the controls, the internal audits and all of the text, including this file.

| role | system | notes |
|---|---|---|
| main author: strategy, cells, search engine, local inequality, `PROOF.md` | Claude, Fable tier | one long session |
| certificate format (`proof/CERTIFICATE.md`), trace emission in the engine, controls, run integration | Claude, Opus tier | a sub-agent of the main session; it had read the engine |
| certificate checker `check/sqcheck.c` | Claude, Opus tier | a fresh sub-agent that was given the specification but not the engine; see `proof/INDEPENDENCE.md` |
| two internal audits (soundness of the engine; the local inequality of `PROOF.md` §6) | Claude sub-agents of the main session | tier not recorded; their findings were fixed before the recorded run |

Reasoning settings were not recorded. The audits above were made inside the project by the same
family of systems: they are not independent reviews. Two AI systems of other families (GPT Astra 6.3 and
Gemini Neon) reviewed `v1.0` on 19 December 2026; their reports and what was done about each finding are
in `reviews/`. No human expert has reviewed the argument or the code. `PROOF.md` §0 and §8 state what is and is not established.

## Prior work

* **The packing (upper bound).** The packing of 19 unit squares in a square of side `3 + 4√2/3` is
  due to Robert Wainwright (1979), as recorded by the Squares Project (squaremath.org).
  `data/wainwright19.json` restates its coordinates exactly.
* **Priority for the lower bound.** A Lean 4 proof of `s(19) = 3 + 4√2/3` by Oscar Fitzharding was
  reported on 16 October 2026 (Squares Project entry T-194; repository `ofitzharding/sq19`). This
  repository claims no priority. Its overall strategy (one-square cells, a census of occupancy
  patterns, a "capture" step near Wainwright's packing, a three-chain local inequality) follows the
  outline of that proof as summarised by the Squares Project. The cells, the engine, the certificate
  format, the checker, the derivation of the local inequality and all code were made independently.
* **What was read of that work.** The Squares Project's frontier page and frontier note for `n = 19`,
  its reviews of the reported proof and the README files of its retained packets. The Lean sources of
  `ofitzharding/sq19` were not opened at any point; a copy of the Squares Project's files held in a
  scratch directory contained them, and a search of the session transcript found no read of any of them.
* **The Squares Project** (squaremath.org; repository `jlevy/squares`). Its frontier page identified
  the problem, and its evidence rules (`epistemics.md` and its result-import runbook, read in
  December 2026) shaped the certificate, the independent checker and the controls.

## Software

Python 3.14.4 with mpmath 1.3.0 (interval arithmetic) and SymPy 1.14.0 (one symbolic identity); a C
compiler with `__int128` (the recorded run used Apple clang 21.0.0 on arm64); zstd only if
certificates are stored. None of these is included in this repository.

## Licence

Copyright 2026 Migael Strydom. Licensed under the Apache License, Version 2.0; see `LICENSE`.
