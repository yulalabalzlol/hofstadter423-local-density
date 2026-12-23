# Restricted differences and the growth of Hofstadter’s consecutive-sum sequence

**Gerard Chang · v2.0.0-rc1 · 23 December 2026**

The [manuscript](Hofstadter423_v2_RC1.pdf) derives the bound $a_n \le n^{18/13+\varepsilon}$ for each fixed $\varepsilon>0$ and all sufficiently large $n$, using two uniform estimates for convex sequences. Whether $a_n/n\to1$ remains open in this work. Independent review and assessment of novelty are pending.

## What Lean establishes

[Hofstadter423_v2.lean](Hofstadter423_v2.lean) constructs the sequence, proves uniqueness and proves the finite restricted-multiplicity inequality. The starter, scale selection and collision estimates are proved internally. The final theorem takes one explicit mathematical hypothesis, `Hof423.ConvexMoments`, which packages two estimates. See the [verification notes](review/verification.md) and the [printed declarations](review/signature.txt).

## Reproduce

Use this directory as a separate Lake project. The parent repository's original Lean toolchain remains independent. On Linux with elan, Python 3.10+, Git and GNU coreutils, run from this directory

```sh
elan toolchain install "$(cat lean-toolchain)"
lake update
lake exe cache get
bash scripts/verify.sh
```

Both Lean and Mathlib use v4.24.0. For a local matching installation with Lean on PATH and the Mathlib oleans on LEAN_PATH, run `bash scripts/verify.sh --local`. The dry run used the local path. Fresh network installation and GitHub Actions require a separate run. The workflow has read-only permissions.

Optional manuscript rebuild with Typst 0.15 and Libertinus Serif

```sh
typst compile Manuscript.typ rebuilt.pdf
```

The PDF checksum identifies the distributed copy. A rebuild can differ in timestamps and fonts.

## Attribution

This is an AI-derived draft. Gerard Chang directed the work. ChatGPT and Codex contributed mathematical derivations, formalization, code, tests and writing. See the manuscript for attribution to earlier work and the assumptions used. No institutional endorsement is implied.
