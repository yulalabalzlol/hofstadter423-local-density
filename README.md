# Hofstadter consecutive-sum sequence — local-density bootstrap

[![Lean verification](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/workflows/lean.yml)

**Status: research draft for independent review, 5 December 2026.** not a published theorem announcement, peer-reviewed paper, or resolution of Erdős Problem #423. Authorship is not finalized.

The proposed result is `a_n = O_epsilon(n^(sqrt(2)+epsilon))` for every positive epsilon, using a previously established `O(n^1.7)` bound. The preserved V9 Lean file formalizes the implication from the greedy rule and that external starting estimate; the operator reported a clean axiom audit on 5 December 2026. GitHub Actions independently compiled V9 and verified all 40 reports. The standard-definition bridge and its remaining assumption are documented in [the verification notes](review/verification.md). Novelty review remains open.

## Contents

- `manuscript/main.pdf`: five-page conventional mathematical proof with expanded fixed-point derivation for review.
- `manuscript/main.tex`: editable LaTeX source (compile twice with `pdflatex main.tex`).
- `lean/Hofstadter423_V9_WindowRepair.lean`: unchanged 1,900-line source tested by the operator.
- `review/reported-audit.txt`: selected verbatim lines from the operator's reported V9 diagnostic output, not a locally generated compiler log.
- `review/verification.md`: assumptions, theorem mapping, reproduction and reviewer checklist.
- `SHA256SUMS`: checksums of the preserved Lean source and PDF.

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

The project operator initiated and directed the investigation, ran the online Lean checks, and reported the outputs. ChatGPT substantially assisted the mathematical derivation, proof development, Lean code, iterative repairs and manuscript drafting. Final human authorship, licensing and publication decisions are pending. No endorsement by NTU, the cited researchers or the Lean/Mathlib projects is implied.

Please review the manuscript and its assumptions before citing this work as a result. Do not interpret a successful axiom audit as establishing novelty, authorship, or peer review.
