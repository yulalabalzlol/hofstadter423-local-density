# Independent review checklist

## Definition correspondence

The bridge reproduces the declarations of `Erdos423.IsConsecutiveBlockSum` and `Erdos423.IsHofstadterSeq` from revision `35e92bf1e2652d59a6f1a104cff7b81d001a6bc8`. The definitions keep their upstream namespace and bodies. The checker compares each declaration with a SHA-256 digest taken from that revision. The upstream research statements are outside the imported environment. [Official Lean source](https://github.com/google-deepmind/formal-conjectures/blob/35e92bf1e2652d59a6f1a104cff7b81d001a6bc8/FormalConjectures/ErdosProblems/423.lean#L48-L61)

At standard stage `n+1`, set `a t = b (t+1)` and `S j = ∑ t < j, a t`. The inclusive interval `[u,v]` maps to the half-open interval `[u−1,v)`. Its length is at least two, its right endpoint is at most `n`, and its sum is `S v − S (u−1)`. Conversely, the V9 endpoints `i,j` give the standard interval `[i+1,j]`. The two seeds, strict increase, representation and least-candidate conditions then yield both directions of the sequence equivalence.

The construction takes the least admissible natural number at each stage. The last two earlier terms supply a candidate because the earlier of the two is positive. Strong induction shows that two standard solutions agree at every positive index. The standard predicate allows an arbitrary value at zero. Specifying that value gives a unique total function for each choice. The V9 term sequence and its prefix sums form a unique pair without a padding parameter.

## External input and bound

Tang's Theorem 6 states that for every real δ > 0 there is C > 0 such that b(n) ≤ C n^(4175/2506 + δ) at every n ≥ 1. The definition `TangBound b` expresses exactly this estimate for the sequence under consideration. Lean proves that δ = 17/10 − 4175/2506 is positive and that the exponent then equals 17/10. At zero-based index n the base is exactly n+1. The final theorem takes only the official sequence predicate and this instance of Tang's estimate. The input's analytic proof, the endpoint exponent √2, and the conjecture b(n) = n + o(n) remain outside the result. [Tang, Theorem 6](https://arxiv.org/html/2603.09939v3#S1.Thmtheorem6)

## Exact public theorem signatures

These declarations are in `Hofstadter423`, with `Erdos423` open. `shift b n = b (n+1)` and `prefixSum a n = ∑ i ∈ Finset.range n, a i`.

```lean
theorem block_iff_prefix (b : ℕ → ℕ) (n m : ℕ) :
    IsConsecutiveBlockSum b (n + 1) m ↔
    ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ prefixSum (shift b) j - prefixSum (shift b) i = m

theorem standard_iff_greedy (b : ℕ → ℕ) :
    IsHofstadterSeq b ↔ Greedy (shift b) (prefixSum (shift b))

theorem greedy_prefix_unique {a S : ℕ → ℕ} (h : Greedy a S) : S = prefixSum a

theorem standard_exists : ∃ b : ℕ → ℕ, IsHofstadterSeq b

theorem standard_unique_pos {b c : ℕ → ℕ} (hb : IsHofstadterSeq b)
    (hc : IsHofstadterSeq c) (n : ℕ) : 1 ≤ n → b n = c n

theorem standard_exists_unique_with_zero (z : ℕ) :
    ∃! b : ℕ → ℕ, b 0 = z ∧ IsHofstadterSeq b

theorem greedy_exists_unique : ∃! p : (ℕ → ℕ) × (ℕ → ℕ), Greedy p.1 p.2

theorem tang_to_globalPower {b : ℕ → ℕ} (hTang : TangBound b) :
    GlobalPower (shift b) (17/10)

theorem standard_upper_bound {b : ℕ → ℕ} (hb : IsHofstadterSeq b) (hTang : TangBound b) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (b n : ℝ) ≤ C * (n : ℝ) ^ (Real.sqrt 2 + ε)
```

## Independent compiler verification

GitHub Actions independently compiled the full V9 file on Ubuntu with Lean 4.37.0-rc2 and Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. All 40 V9 declarations passed the axiom audit. The bridge run compiled the separate Lean file, matched both upstream definitions, and passed all 14 public declaration audits. The shared foundational allowlist is `propext`, `Classical.choice`, and `Quot.sound`. The external Tang premise appears in the theorem type. [V9 compiler log](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/runs/47551606355) · [Successful bridge compiler log](https://github.com/yulalabalzlol/hofstadter423-local-density/actions/runs/47608316299/job/145951948376)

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

- [x] Reproduce V9 with the recorded Lean toolchain and Mathlib commit on GitHub Actions.
- [x] Record the full compiler output and version information in the linked GitHub Actions job.
- [ ] Ask an independent mathematician to review the ordinary proof and priority.
- [ ] Review authorship, AI disclosure and license before posting.
- [ ] Do not describe the density-one conjecture or the energy-assisted bound as solved.
