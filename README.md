# Nineteen unit squares in a square

A computer-assisted proof attempt of

    s(19) = 3 + 4√2/3 ≈ 4.885618

i.e. that Wainwright's 1979 packing of 19 unit squares is optimal. **Status: complete as a
computation, unreviewed as a proof.** Read section 0 of [PROOF.md](PROOF.md) before relying on it.

## What is here

| path | content |
|---|---|
| `PROOF.md` | the argument: cells → census → capture → local inequality |
| `src/sqx.c` | the search engine (untrusted); writes a certificate with `TRACE=-` |
| `check/sqcheck.c` | the independent certificate checker (integers only; trusted) |
| `proof/CERTIFICATE.md` | certificate format, checker obligations, and the theorem acceptance implies |
| `proof/INDEPENDENCE.md` | who wrote what, from what |
| `proof/controls.py` | negative/positive controls for the checker (`results/controls/`) |
| `proof/fuzz.py` | fuzz control: corrupted certificates of feasible cases are never accepted as infeasible (`results/controls/fuzz.json`) |
| `check/refcheck.py`, `proof/trace_tool.py` | slow reference checker and trace decoder (testing only) |
| `proof/cells.py` | the 25 cells, exact tiling and symmetry checks |
| `proof/endgame.py` | the rigorous local test around Wainwright's packing (interval arithmetic) |
| `proof/verify_upper.py` | exact check of Wainwright's packing in ℚ(√2) |
| `proof/run_all.py` | runs everything and writes `results/` |
| `results/` | output of the run described in PROOF.md (`work/` holds leaf dumps and instances) |
| `data/wainwright19.json` | Wainwright's packing, exact coordinates |
| `explore/` | exploratory scripts (numerical probes, prototypes); not part of the proof |
| `reviews/` | two external AI reviews of `v1.0` and what was done about each finding |
| `CREDITS.md` | people, AI assistance, prior work and what was read of it |
| `LICENSE`, `requirements.txt` | Apache-2.0; pinned Python packages |

## Reproducing

    python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
    .venv/bin/python proof/run_all.py          # needs a C compiler with __int128 and zstd only with CERT_STORE; ≈ 20 min on 9 cores
    .venv/bin/python proof/controls.py         # controls: mutated certificates must be rejected
    .venv/bin/python proof/fuzz.py             # fuzz control on feasible cases (≈ 35 min)
    sh proof/manifest.sh                       # rewrites results/MANIFEST.sha256 (hashes of sources and results)

It ends with `ALL STEPS PASSED` if every step succeeds. Set `NW` to change the number of workers. Every engine
run is piped into the checker `build/sqcheck`; the recorded verdicts and leaf boxes are the checker's. The
certificates (4.5 GB in total) are not stored unless `CERT_STORE=<dir>` is set; their SHA-256 values are in
the result files.

## Result of the run in `results/`

Every result below was accepted by the checker from the engine's certificates (284.6 M records, 4.5 GB;
engine 5,288 CPU-s, checker 706 CPU-s). Not reviewed by any person outside the project, not formalised.

The run was repeated on Linux x86-64 with gcc (`results/linux-x86_64/`): different certificates, all accepted
by the checker, same outcome.

* Upper bound: Wainwright's packing verified exactly.
* 25 cells cover the centre box; no cell can hold two centres.
* 22,475 symmetry classes of occupancy patterns at container side `Lc = 20983569888/2³² > L*`:
  22,466 excluded by propagation, 6 by one extra split, 3 handled by the local analysis.
* The 3 remaining classes (Wainwright's own pattern and two neighbours): 121 angle pieces in total,
  77 excluded by the engine, 39 closed by the local inequality `L ≥ L*`, 5 subdivided further
  (their sub-pieces are among the 121).

## Credits and licence

The packing is Robert Wainwright's (1979). A Lean 4 proof of the same statement by Oscar Fitzharding was
reported in October 2026 and has priority; this repository is an independent second derivation along the
outline of that proof. Everything here was produced by AI systems of the Claude family, and no person has
verified it. See [CREDITS.md](CREDITS.md) for the details, including what was and was not read of the
prior work.

Licensed under the Apache License, Version 2.0 ([LICENSE](LICENSE)).
