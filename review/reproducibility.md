# Independent reproduction

The unchanged V9 source and manuscript match the original package's Git blob IDs. Both recorded SHA-256 checksums match locally.

The candidate reproduction environment is Lean 4.37.0-rc2 and Mathlib commit 0c200c9b54fe785fbaeea52be8f47c60245788bc. The exact successful playground environment remains unconfirmed. Run `lake update` to resolve dependencies and retain the resulting `lake-manifest.json` after the first successful build for a fully locked dependency graph.

With elan, Python 3 and sha256sum installed on Linux:

```sh
lake update
lake exe cache get
bash scripts/verify.sh
```

The workflow checks the compiler exit code, source and PDF checksums, all 40 explicit axiom reports, and the end marker. It does not establish novelty, authorship or the external starting theorem. CI is not yet run. Do not replace failed proofs with admitted statements.
