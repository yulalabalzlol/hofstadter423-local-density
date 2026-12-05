# Independent review checklist

## Mathematical statement and external dependency

- Compare the predicate `Greedy` with Definition 1 of Tang, arXiv:2603.09939v3 (https://arxiv.org/html/2603.09939v3). The paper is one-based; Lean is zero-based. The sequence is strictly increasing, has seeds 1 and 2, and every term after the seeds is both representable and minimal.
- Tang's Theorem 6 already yields a starter exponent 4175/2506 + epsilon < 1.7 for sufficiently small epsilon. Section 6.2 records the further 688/413 + epsilon estimate. These are external input, not verified in V9. The HTML text was inspected on 5 December 2026.
- Confirm the formalized `Greedy` predicate is inhabited by the actual recursively constructed sequence; this is justified in the manuscript by the sum of the final two earlier terms, not by a Lean existence declaration.
- Compare with the upstream Formal Conjectures formulation (https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB423%C2%BB/). A machine-checked equivalence with that library is not included.

## Proof map

| Manuscript step | V9 declaration(s) |
|---|---|
| Greedy closure | `fixed_point`, `positive_difference` |
| Finite collision count | `fixed_lag_unique`, `collision_lag_bound`, `finite_collision_count`, `finite_local_bound` |
| Local-to-global conversion | `global_of_local` |
| Prefix growth and spacing | `prefix_lower_from_local`, `prefix_upper_from_local`, `prefix_spacing_from_local` |
| Window selection | `high_window_suffix`, `dyadic_log_power`, `window_power_from_local` |
| Bootstrap | `finite_scale_budget`, `choose_scale_exponents`, `scale_selection_from_window`, `scale_selection`, `elementary_bridge_from_scales` |
| Initial estimate | `starter_from_published` |
| Iteration and conclusion | `elementary_iteration`, `elementary_from_published` |

The manuscript uses the elementary harmonic-sum bound for suffix selection; the Lean file uses a dyadic bound. Their quantitative consequences agree. The source still contains historical comments saying "NOT COMPILED" or describing earlier proof obligations; the file is deliberately unmodified to preserve the reported verified snapshot.

## Novelty review

- Tang v3 and the later Sothanaphan refinement are explicit benchmarks. Cushman–Demeter–Wu arXiv:2608.12316v3 gives a convex difference-set exponent of 5/3 minus an arbitrarily small loss; Tang's transfer formula gives 3/2 plus an arbitrarily small loss. The proposed sqrt(2) exponent improves these benchmarks.
- Search the complete Erdős #423 discussion archive and other current manuscripts for prior local-density bootstraps. Direct access to the original problem and forum pages was unsuccessful during this review, although indexed search snippets and the problem mirror were available. Novelty is NOT established.
- Review whether the proposed argument is independently interesting and whether related work must be cited, including new consecutive-sums papers.

## Reproduction before dissemination

- [ ] Rerun exact source with a recorded Lean toolchain and Mathlib commit.
- [ ] Preserve full compiler output and version info, not just selected lines.
- [ ] Ask an independent mathematician to review the ordinary proof and priority.
- [ ] Review authorship, AI disclosure and license before posting.
- [ ] Do not describe the density-one conjecture or the energy-assisted bound as solved.
