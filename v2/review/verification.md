# Verification record

The manuscript and source are intended for review together. The compiler log is from a direct run of Lean 4.24.0 against cached Mathlib v4.24.0. The source is identical to the previous private v2 file. A new independent import test checks the specialized statement, existence, uniqueness and local count. This is an automated test, not independent peer review.

| Claim | Declaration in Hof423 | Scope |
|---|---|---|
| Existence and uniqueness | hof_greedy, Greedy.unique | Unconditional |
| Weighted finite inequality | restrictedMoment | Finite integer coordinates, positive cardinality and shift budget |
| Local starter | hof_local | Unconditional |
| Actual high endpoints | Greedy.highBlocks | Derived from the current local estimate |
| Rounding and assembly | chooseSize, Greedy.assemble | Numerical selection and construction |
| Positive collisions | forwardCount | Injection for a separated high block and a low block |
| Moment identifications | cubeEq, sixEq | Ordered tuple counts |
| Final exponent | hof_growth | ConvexMoments |

## External estimates

For every positive θ there is a common threshold for all increasing strictly convex integer sequences. On their first m terms the sum of cubed difference multiplicities is at most m^(3+θ), and the ordered three-sum energy is at most m^(4+θ). See [Cushman, Demeter and Wu, v3](https://arxiv.org/pdf/2608.12316v3), Definition 1.4, Corollary 4.1 and Proposition 4.4. Use the corollary at θ/2, then absorb the constant. For the third difference moment absorb the logarithm and constant. This use of the preprint is external to Lean.

## Audit

The runner verifies file hashes, compiles with warnings treated as errors, checks 30 printed axiom lists, imports the resulting module and compares the printed definitions with the reference output. It also runs exact finite tests and checks their transcript. Only propext, Classical.choice and Quot.sound are permitted in the printed dependency lists. The axiom report cannot certify the truth of theorem arguments.

The formal recurrence uses a dummy zero. For k ≥ 2 it chooses the least available value strictly larger than a(k) from a block of length at least two ending at or before k. Positive-index statements agree with the ordinary convention.
