# Independent reproduction

The unchanged V9 source and manuscript match the original package's Git blob IDs. Both recorded SHA-256 checksums match locally.

The reproduction environment pins Lean 4.37.0-rc2 in `lean-toolchain` and Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc and its transitive dependencies in `lake-manifest.json`. The exact successful playground environment remains unconfirmed.

With elan, Python 3 and sha256sum installed on Linux:

```sh
lake exe cache get
bash scripts/verify.sh
```

The workflow checks the compiler exit code, source and PDF checksums, all 40 explicit axiom reports, and the end marker. It does not establish novelty, authorship or the external starting theorem. Do not replace failed proofs with admitted statements.
