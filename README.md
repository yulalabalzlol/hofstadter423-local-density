# Hofstadter consecutive-sum sequence — local-density bootstrap

**Status: research draft for independent review, 5 December 2026.** This is an AI-assisted research artifact, not a published theorem announcement, peer-reviewed paper, or resolution of Erdős Problem #423. Authorship is not finalized.

The proposed result is `a_n = O_epsilon(n^(sqrt(2)+epsilon))` for every positive epsilon, using a previously established `O(n^1.7)` bound. The preserved V9 Lean file formalizes the implication from the greedy rule and that external starting estimate; the operator reported a clean axiom audit on 5 December 2026. Independent reproduction and novelty review are outstanding.

## Contents

- `manuscript/main.pdf`: five-page conventional mathematical proof with expanded fixed-point derivation for review.
- `manuscript/main.tex`: editable LaTeX source (compile twice with `pdflatex main.tex`).
- `lean/Hofstadter423_V9_WindowRepair.lean`: unchanged 1,900-line source tested by the operator.
- `review/reported-audit.txt`: selected verbatim lines from the operator's reported V9 diagnostic output, not a locally generated compiler log.
- `review/verification.md`: assumptions, theorem mapping, reproduction and reviewer checklist.
- `SHA256SUMS`: checksums of the preserved Lean source and PDF.

## Reproduce the Lean audit

1. Open https://live.lean-lang.org/ and choose a Mathlib-enabled environment.
2. Paste the entire `.lean` file. Inspect all diagnostics, including the end marker.
3. In particular, check `#print axioms Hofstadter423.elementary_from_published` and `#print Hofstadter423.ElementaryTarget`. The expected dependency list is `propext, Classical.choice, Quot.sound` (no `sorryAx`).
4. Record the exact Lean and Mathlib versions and rerun independently. The V9 version was not captured in the provided output, so no pinned reproducible build is claimed yet.

The final theorem takes `Greedy a S` and `GlobalPower a (17/10)` as arguments. Tang's external theorem supplies the latter; it is not proved in Lean here. The stronger energy-assisted result in the file remains conditional on an unproved bridge and is not claimed by this manuscript.

## Attribution and AI disclosure

The project operator initiated and directed the investigation, ran the online Lean checks, and reported the outputs. ChatGPT substantially assisted the mathematical derivation, proof development, Lean code, iterative repairs and manuscript drafting. Final human authorship, licensing and publication decisions are pending. No endorsement by NTU, the cited researchers or the Lean/Mathlib projects is implied.

Please review the manuscript and its assumptions before citing this work as a result. Do not interpret a successful axiom audit as establishing novelty, authorship, or peer review.
