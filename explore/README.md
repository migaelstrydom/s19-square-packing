# Exploratory scripts

These are the numerical probes and prototypes that led to the proof. They are kept for the record only.

* They are **not part of the proof** and nothing in `proof/`, `check/` or `src/` uses them.
* They are unmaintained and may not run as they stand: several expect earlier builds of the engine
  and work files in a scratch directory (set `SQ_SCRATCH`), and some need numpy and scipy.
* Where a script here has the same name as one in `proof/` (`cells.py`, `endgame.py`), the version
  in `proof/` is the one the proof uses.
* `sqprop.c` and `sqprop2.c` are floating-point prototypes of the search engine; the engine the
  proof uses is `src/sqx.c`.
