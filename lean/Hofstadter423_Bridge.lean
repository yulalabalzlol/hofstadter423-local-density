/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Hofstadter423_V9_WindowRepair

/-! The following two definitions are reproduced verbatim from
google-deepmind/formal-conjectures, commit 35e92bf1e2652d59a6f1a104cff7b81d001a6bc8,
FormalConjectures/ErdosProblems/423.lean. Only these two definitions are used. -/

open Finset BigOperators

namespace Erdos423

/-- `IsConsecutiveBlockSum a k m` means that $m$ equals the sum of at least two
    consecutive terms of the sequence $a$, using indices from $\{1, \ldots, k - 1\}$.
    That is, there exist $i, j$ with $1 \le i$, $i + 1 \le j$, $j \le k - 1$ such that
    $m = a(i) + a(i+1) + \cdots + a(j)$. -/
def IsConsecutiveBlockSum (a : ℕ → ℕ) (k : ℕ) (m : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i + 1 ≤ j ∧ j + 1 ≤ k ∧
    m = ∑ l ∈ Finset.Icc i j, a l

/-- The Hofstadter sequence (OEIS A005243): $a(1) = 1$, $a(2) = 2$, and for $k \ge 3$,
$a(k)$ is the least integer $> a(k-1)$ that equals the sum of at least two consecutive terms from
$\{a(1), \ldots, a(k-1)\}$. The sequence begins $1, 2, 3, 5, 6, 8, 10, 11, \ldots$. -/
def IsHofstadterSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
  ∀ k : ℕ, 3 ≤ k →
    IsConsecutiveBlockSum a k (a k) ∧
    a (k - 1) < a k ∧
    ∀ m : ℕ, a (k - 1) < m → m < a k → ¬IsConsecutiveBlockSum a k m

end Erdos423

namespace Hofstadter423

open Erdos423

def shift (b : ℕ → ℕ) (n : ℕ) : ℕ := b (n + 1)

def prefixSum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, a i

theorem block_iff_prefix (b : ℕ → ℕ) (n m : ℕ) :
    IsConsecutiveBlockSum b (n + 1) m ↔
    ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ prefixSum (shift b) j - prefixSum (shift b) i = m := by
  have interval (i j : ℕ) (h : i ≤ j) :
      prefixSum (shift b) j - prefixSum (shift b) i = ∑ t ∈ Icc (i + 1) j, b t := by
    have split := sum_range_add_sum_Ico (shift b) h
    change prefixSum (shift b) i + _ = prefixSum (shift b) j at split
    have hs : ∑ t ∈ Ico i j, shift b t = ∑ t ∈ Icc (i + 1) j, b t := by
      unfold shift
      rw [sum_Ico_add', Ico_add_one_right_eq_Icc]
    rw [← hs]
    omega
  constructor
  · rintro ⟨u, v, hu, huv, hv, hm⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show u ≠ 0 by omega)
    exact ⟨i, v, by omega, by omega, (interval i v (by omega)).trans hm.symm⟩
  · rintro ⟨i, j, hij, hj, hm⟩
    exact ⟨i+1, j, by omega, by omega, by omega, hm.symm.trans (interval i j (by omega))⟩

theorem standard_iff_greedy (b : ℕ → ℕ) :
    IsHofstadterSeq b ↔ Greedy (shift b) (prefixSum (shift b)) := by
  constructor
  · rintro ⟨h1, h2, rule⟩
    refine ⟨strictMono_nat_of_lt_succ ?_, h1, h2, by simp [prefixSum],
      fun k => by simp [prefixSum, sum_range_succ], ?_, ?_⟩
    · intro k
      cases k with
      | zero => change b 1 < b 2; omega
      | succ k => simpa [shift] using (rule (k+3) (by omega)).2.1
    · intro n hn
      exact (block_iff_prefix b n _).mp (rule (n+1) (by omega)).1
    · intro n m i j hn hij hj he hlt
      have hm := (block_iff_prefix b n m).mpr ⟨i, j, hij, hj, he⟩
      have hp : b n < m := by simpa [shift, Nat.sub_add_cancel (show 1 ≤ n by omega)] using hlt
      by_contra! h
      exact (rule (n+1) (by omega)).2.2 m (by simpa using hp) h hm
  · intro h
    refine ⟨h.seed0, h.seed1, ?_⟩
    intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hn : 2 ≤ n := by omega
    have prev : shift b (n - 1) = b n := by simp [shift, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    refine ⟨(block_iff_prefix b n _).mpr (h.generated n hn), ?_, ?_⟩
    · simpa [prev, shift, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        h.increasing (show n-1 < n by omega)
    · intro m hp hm hs
      obtain ⟨i, j, hij, hj, he⟩ := (block_iff_prefix b n m).mp hs
      exact hm.not_ge (h.minimal n m i j hn hij hj he (by simpa [prev] using hp))

theorem greedy_prefix_unique {a S : ℕ → ℕ} (h : Greedy a S) : S = prefixSum a := by
  funext n
  induction n with
  | zero => simpa [prefixSum] using h.prefix0
  | succ n ih => rw [h.step, ih]; simp [prefixSum, sum_range_succ]

private theorem block_congr {a b : ℕ → ℕ} {k m : ℕ}
    (h : ∀ i, 1 ≤ i → i < k → a i = b i) :
    IsConsecutiveBlockSum a k m ↔ IsConsecutiveBlockSum b k m := by
  have transfer {f g : ℕ → ℕ} (eqv : ∀ i, 1 ≤ i → i < k → f i = g i)
      (hs : IsConsecutiveBlockSum f k m) : IsConsecutiveBlockSum g k m := by
    obtain ⟨i,j,hi,hij,hj,he⟩ := hs
    refine ⟨i,j,hi,hij,hj, he.trans (sum_congr rfl ?_)⟩
    intro t ht
    obtain ⟨hl,hr⟩ := mem_Icc.mp ht
    exact eqv t (by omega) (by omega)
  exact ⟨transfer h, transfer (fun i hi hk => (h i hi hk).symm)⟩

private def candidates (b : ℕ → ℕ) (k : ℕ) : Set ℕ :=
  {m | b (k-1) < m ∧ IsConsecutiveBlockSum b k m}

private theorem candidates_nonempty (b : ℕ → ℕ) {k : ℕ} (hk : 3 ≤ k)
    (hp : 0 < b (k-2)) : (candidates b k).Nonempty := by
  let i := k - 2
  have hi : i + 1 = k - 1 := by dsimp [i]; omega
  have pair : Icc i (i+1) = {i, i+1} := by ext t; simp; omega
  refine ⟨b i + b (i+1), ?_, i, i+1, by dsimp [i]; omega, le_rfl, by omega, ?_⟩
  · rw [hi]; change 0 < b i at hp; omega
  · rw [pair, sum_pair (by omega : i ≠ i+1)]

private noncomputable def canonical (k : ℕ) : ℕ :=
  if k < 3 then k else
    sInf (candidates (fun i => if _h : i < k then canonical i else 0) k)
termination_by k

private theorem canonical_step {k : ℕ} (hk : 3 ≤ k) :
    canonical k = sInf (candidates canonical k) := by
  conv_lhs => rw [canonical]
  rw [ite_eq_right (by omega)]
  congr 1
  ext m
  change (_ < m ∧ _) ↔ (_ < m ∧ _)
  simp only [dite_eq_left (show k-1 < k by omega)]
  exact and_congr_right fun _ => block_congr (fun i _ hi => dite_eq_left hi)

private theorem canonical_pos (k : ℕ) : 1 ≤ k → 0 < canonical k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hsmall : k < 3
    · rw [canonical, ite_eq_left hsmall]; omega
    · have hn := candidates_nonempty canonical (by omega : 3 ≤ k) (ih (k-2) (by omega) (by omega))
      have hm := Nat.sInf_mem hn
      rw [canonical_step (by omega : 3 ≤ k)]
      exact lt_of_le_of_lt (Nat.zero_le _) hm.1

theorem standard_exists : ∃ b : ℕ → ℕ, IsHofstadterSeq b := by
  refine ⟨canonical, by rw [canonical]; decide, by rw [canonical]; decide, ?_⟩
  intro k hk
  have hn := candidates_nonempty canonical hk (canonical_pos (k-2) (by omega))
  have hm := Nat.sInf_mem hn
  have eqn := canonical_step hk
  refine ⟨eqn.symm ▸ hm.2, eqn.symm ▸ hm.1, ?_⟩
  intro m hp hl hs
  have := Nat.sInf_le (s := candidates canonical k) (show m ∈ candidates canonical k from ⟨hp,hs⟩)
  omega

theorem standard_unique_pos {b c : ℕ → ℕ} (hb : IsHofstadterSeq b)
    (hc : IsHofstadterSeq c) (n : ℕ) : 1 ≤ n → b n = c n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n; exact hb.1.trans hc.1.symm
    by_cases h2 : n = 2
    · subst n; exact hb.2.1.trans hc.2.1.symm
    have hk : 3 ≤ n := by omega
    obtain ⟨bg, bp, bm⟩ := hb.2.2 n hk
    obtain ⟨cg, cp, cm⟩ := hc.2.2 n hk
    have prev := ih (n-1) (by omega) (by omega)
    have same (m : ℕ) := @block_congr b c n m (fun i hi hlt => ih i hlt hi)
    rcases lt_trichotomy (b n) (c n) with h | h | h
    · exact False.elim (cm _ (by omega) h ((same _).mp bg))
    · exact h
    · exact False.elim (bm _ (by omega) h ((same _).mpr cg))

/-- Each choice of the unused zeroth value gives a unique total representative. -/
theorem standard_exists_unique_with_zero (z : ℕ) :
    ∃! b : ℕ → ℕ, b 0 = z ∧ IsHofstadterSeq b := by
  obtain ⟨b, hb⟩ := standard_exists
  let c : ℕ → ℕ := fun n => Nat.casesOn (motive := fun _ => ℕ) n z (shift b)
  have hc : IsHofstadterSeq c := (standard_iff_greedy c).mpr ((standard_iff_greedy b).mp hb)
  refine ⟨c, ⟨rfl, hc⟩, ?_⟩
  rintro d ⟨hd0, hd⟩
  funext n
  cases n with
  | zero => exact hd0
  | succ n => exact standard_unique_pos hd hc (n+1) (by omega)

theorem greedy_exists_unique : ∃! p : (ℕ → ℕ) × (ℕ → ℕ), Greedy p.1 p.2 := by
  obtain ⟨b, hb⟩ := standard_exists
  refine ⟨(shift b, prefixSum (shift b)), (standard_iff_greedy b).mp hb, ?_⟩
  rintro ⟨a,S⟩ h
  change Greedy a S at h
  have hs := greedy_prefix_unique h
  let c : ℕ → ℕ := fun n => Nat.casesOn (motive := fun _ => ℕ) n 0 a
  have gh : Greedy a (prefixSum a) := hs ▸ h
  have hc : IsHofstadterSeq c := (standard_iff_greedy c).mpr gh
  have ha : a = shift b := funext fun n => standard_unique_pos hc hb (n+1) (by omega)
  exact Prod.ext ha (hs.trans (congrArg prefixSum ha))

def TangBound (b : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (b n : ℝ) ≤ C * (n : ℝ) ^ ((4175 : ℝ) / 2506 + δ)

theorem tang_to_globalPower {b : ℕ → ℕ} (hTang : TangBound b) :
    GlobalPower (shift b) (17/10) := by
  obtain ⟨C, hC, hb⟩ := hTang (17/10 - 4175/2506) (by norm_num)
  refine ⟨C,hC, fun n => ?_⟩
  have he : (4175:ℝ)/2506 + (17/10 - 4175/2506) = 17/10 := by ring
  simpa [shift, he, Nat.cast_add, Nat.cast_one] using hb (n+1) (by omega)

theorem standard_upper_bound {b : ℕ → ℕ} (hb : IsHofstadterSeq b) (hTang : TangBound b) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (b n : ℝ) ≤ C * (n : ℝ) ^ (Real.sqrt 2 + ε) := by
  intro ε hε
  obtain ⟨C,hC,h⟩ := elementary_from_published ((standard_iff_greedy b).mp hb)
    (tang_to_globalPower hTang) ε hε
  refine ⟨C,hC,?_⟩
  rintro (_ | n) hn
  · omega
  · simpa [shift] using h n

#print axioms Erdos423.IsConsecutiveBlockSum
#print axioms Erdos423.IsHofstadterSeq
#print axioms shift
#print axioms prefixSum
#print axioms TangBound
#print axioms block_iff_prefix
#print axioms standard_iff_greedy
#print axioms greedy_prefix_unique
#print axioms standard_exists
#print axioms standard_unique_pos
#print axioms standard_exists_unique_with_zero
#print axioms greedy_exists_unique
#print axioms tang_to_globalPower
#print axioms standard_upper_bound
#eval "HOFSTADTER STANDARD BRIDGE - END"

end Hofstadter423
