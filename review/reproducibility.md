# Independent reproduction

Version 1.0 preserves both Lean files. `SHA256SUMS` covers both proofs and the distributed manuscript source and PDF. Rebuilding the PDF with another TeX engine or timestamp may change its bytes.

The reproduction environment pins Lean 4.37.0-rc2 in `lean-toolchain` and Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc and its transitive dependencies in `lake-manifest.json`. The exact successful playground environment remains unconfirmed.

With elan, Python 3 and sha256sum installed on Linux:

```sh
set -e
lake exe cache get
bash scripts/verify.sh
lake env lean lean/Hofstadter423_Bridge.lean > bridge-audit.log 2>&1
python3 scripts/check_bridge.py bridge-audit.log
```

The workflow checks the compiler exit code, source and PDF checksums, all 54 reports across both files (40 V9 and 14 bridge), both upstream definitions, and the two end markers. It does not establish novelty, authorship or the external starting theorem. Do not replace failed proofs with admitted statements.
