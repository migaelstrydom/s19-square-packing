#!/bin/sh
# Rewrites results/MANIFEST.sha256: SHA-256 of every source and result file. Run from the repository root.
set -e
find PROOF.md README.md CREDITS.md LICENSE requirements.txt src check proof data reviews results -type f \
     ! -name MANIFEST.sha256 ! -name '*.pyc' ! -name '*.trc' ! -name .DS_Store ! -path 'results/controls/fuzz_work/*' | LC_ALL=C sort | xargs shasum -a 256 > results/MANIFEST.sha256
wc -l < results/MANIFEST.sha256
