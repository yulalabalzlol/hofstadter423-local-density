# Hofstadter consecutive-sum sequence — local-density bootstrap

## Version 2.0.0-rc1 · draft for review

[Restricted differences and the growth of Hofstadter’s consecutive-sum sequence](v2/Hofstadter423_v2_RC1.pdf) derives exponent 18/13 plus an arbitrary positive loss using two convex moment estimates from Cushman, Demeter and Wu. [Lean verifies the reduction](v2/review/verification.md) with those estimates explicit. The density-one conjecture remains open in this work. The [v2 project](v2/README.md) uses its own Lean 4.24.0 environment.

## Version 1.0 · archived research note

[![Lean verification](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/workflows/lean.yml)

**Version 1.0 · Gerard Chang · 17 December 2026**

School of Physical and Mathematical Sciences, Nanyang Technological University, Singapore

[A Local-Density Bootstrap for the Hofstadter Consecutive-Sum Sequence](manuscript/main.pdf) derives the upper bound `a_n = O_ε(n^(√2+ε))` for every ε > 0 from Tang’s Theorem 6. The analytic proof of that input remains external. This improves the starting estimate and leaves the density-one question in Erdős Problem #423 open. Novelty and independent mathematical review remain pending. A [related project](https://github.com/1337isnot1337/solved-conjectures/tree/84e33a2539f3d0fc9b04671f48bfc6dc4f20c8cb/results/erdos-423-hofstadter) reports a stronger bound and cites version 0.3.

The [main-branch run](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/runs/47609253182) compiled both Lean files, checked both standard definitions and passed all 54 axiom audits (40 V9 and 14 bridge). See the [verification notes](review/verification.md) for exact signatures and assumptions.

## Contents

- `manuscript/main.pdf`: conventional mathematical proof with expanded fixed-point derivation for review.
- `manuscript/main.tex`: editable LaTeX source (compile twice with `pdflatex main.tex`).
- `lean/Hofstadter423_V9_WindowRepair.lean`: unchanged 1,900-line source tested by the operator.
- `lean/Hofstadter423_Bridge.lean`: standard-definition equivalence, existence, uniqueness, Tang exponent conversion and final implication.
- `review/reported-audit.txt`: selected verbatim lines from the operator's reported V9 diagnostic output, not a locally generated compiler log.
- `review/verification.md`: assumptions, theorem mapping, reproduction and reviewer checklist.
- `SHA256SUMS`: checksums of the two unchanged Lean files, manuscript source and PDF.

## Reproduce the Lean audit

With elan, Python 3 and sha256sum installed on Linux, run these commands from the repository root:

```sh
set -e
lake exe cache get
bash scripts/verify.sh
lake env lean lean/Hofstadter423_Bridge.lean > bridge-audit.log 2>&1
python3 scripts/check_bridge.py bridge-audit.log
```

The repository pins Lean in `lean-toolchain` and Mathlib and its transitive dependencies in `lake-manifest.json`. The script compiles the entire V9 file, saves the compiler output to `lean-audit.log`, and checks all 40 explicit axiom reports. It rejects `sorryAx` and any axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The standard one-based conclusion takes `Erdos423.IsHofstadterSeq b` and the external estimate `TangBound b`. The bridge constructs the greedy sequence and proves its uniqueness on positive indices.

The V9 theorem takes `Greedy a S` and `GlobalPower a (17/10)` as arguments. Tang's external theorem supplies the latter; it is not proved in Lean here. The stronger energy-assisted result in the file remains conditional on an unproved bridge and is not claimed by this manuscript.

## Attribution and AI disclosure

**AI declaration – ai-derived.** Gerard Chang directed the investigation, ran the initial online Lean checks and reported the outputs. ChatGPT substantially assisted the mathematical derivation, proof development, Lean code, iterative repairs and manuscript drafting. Codex assisted with the definition bridge, automated verification, reference checks and manuscript revisions. No endorsement by NTU, the cited researchers or the Lean/Mathlib projects is implied.
