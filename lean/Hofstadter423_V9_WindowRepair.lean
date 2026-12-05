import Mathlib

#eval "HOFSTADTER V9 WINDOW REPAIR - START"

/-!
# Erdős 423 — V9 quantitative window repairs (NOT COMPILED)

Zero-based indexing: a 0=1, a 1=2; S j sums a 0 through a (j-1).
Part I preserves the V2 proofs reported successful by the user.
Parts II–VIII add finite collision counting, local counting, inversion,
finite exponent iteration, and a starter from a published growth bound.
The user reported V4 passing its audits. V5 passed four new prefix audits
but failed two real-power rewrites. V6 repairs those two proofs and adds
finite suffix selection, window selection, and local-power spacing estimates.

Earlier elementary target declarations assume ScaleSelection. V7 adds a
proof attempt discharging it in Parts XIII–XIV. The new final declaration
elementary_from_published assumes only Greedy and the external published
starting bound GlobalPower a (17/10).
The energy-assisted target is also derived only conditionally on an
explicit moment bridge; the density-one conjecture is not proved.
There are no admitted proof placeholders or custom axioms in this source.
Successful compilation would not prove the outstanding hypotheses.
-/

namespace Hofstadter423

structure Greedy (a S : ℕ → ℕ) : Prop where
  increasing : StrictMono a
  seed0 : a 0 = 1
  seed1 : a 1 = 2
  prefix0 : S 0 = 0
  step : ∀ k, S (k + 1) = S k + a k
  generated : ∀ n, 2 ≤ n →
    ∃ i j, i + 2 ≤ j ∧ j ≤ n ∧ S j - S i = a n
  minimal : ∀ n t i j, 2 ≤ n → i + 2 ≤ j → j ≤ n →
    S j - S i = t → a (n - 1) < t → a n ≤ t

variable {a S : ℕ → ℕ}

theorem term_lower (h : Greedy a S) (n : ℕ) : n + 1 ≤ a n := by
  induction n with
  | zero => simp [h.seed0]
  | succ n ih =>
    have hs := h.increasing (show n < n + 1 by omega)
    omega

theorem prefix_strict (h : Greedy a S) : StrictMono S := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hp := term_lower h k
  have hs := h.step k
  omega

/-- A block of at least two terms is larger than its final term. -/
theorem block_gt_last (h : Greedy a S) {i j : ℕ}
    (hij : i + 2 ≤ j) : a (j - 1) < S j - S i := by
  have hm := prefix_strict h (show i < j - 1 by omega)
  have hs := h.step (j - 1)
  have he : j - 1 + 1 = j := by omega
  rw [he] at hs
  omega

/-- A block of at least two positive, strictly increasing terms is ≥ 3. -/
theorem block_ge_three (h : Greedy a S) {i j : ℕ}
    (hij : i + 2 ≤ j) : 3 ≤ S j - S i := by
  have hlast := block_gt_last h hij
  have hl := term_lower h (j - 1)
  omega

/-- The greedy rule cannot skip any admissible nontrivial block. -/
theorem block_in_range (h : Greedy a S) {i j : ℕ}
    (hij : i + 2 ≤ j) : ∃ n, a n = S j - S i := by
  classical
  let t := S j - S i
  have ht : 3 ≤ t := block_ge_three h hij
  have he : ∃ n, t ≤ a n := ⟨t, by
    have hl := term_lower h t
    omega⟩
  let n := Nat.find he
  have hn : t ≤ a n := Nat.find_spec he
  have hmin : ∀ k < n, ¬ t ≤ a k := by
    intro k hk
    exact Nat.find_min he hk
  have hn2 : 2 ≤ n := by
    by_contra hc
    have hn1 : n ≤ 1 := by omega
    have ha := h.increasing.monotone hn1
    rw [h.seed1] at ha
    omega
  have hjn : j ≤ n := by
    by_contra hc
    have hj : n ≤ j - 1 := by omega
    have ha := h.increasing.monotone hj
    have hl : a (j - 1) < t := block_gt_last h hij
    omega
  have hp : a (n - 1) < t := by
    have hn' : n - 1 < n := by omega
    exact lt_of_not_ge (hmin (n - 1) hn')
  have ha : a n ≤ t := h.minimal n t i j hn2 hij hjn rfl hp
  exact ⟨n, le_antisymm ha hn⟩

/-- Exact nontrivial fixed-point identity, not merely closure. -/
theorem fixed_point (h : Greedy a S) (t : ℕ) :
    (∃ n, a n = t) ↔
    t = 1 ∨ t = 2 ∨ ∃ i j, i + 2 ≤ j ∧ S j - S i = t := by
  constructor
  · rintro ⟨n, hn⟩
    by_cases h0 : n = 0
    · left
      subst n
      rw [h.seed0] at hn
      exact hn.symm
    by_cases h1 : n = 1
    · right; left
      subst n
      rw [h.seed1] at hn
      exact hn.symm
    · right; right
      obtain ⟨i, j, hij, _, he⟩ := h.generated n (by omega)
      exact ⟨i, j, hij, he.trans hn⟩
  · rintro (h1 | h2 | ⟨i, j, hij, ht⟩)
    · exact ⟨0, h.seed0.trans h1.symm⟩
    · exact ⟨1, h.seed1.trans h2.symm⟩
    · obtain ⟨n, hn⟩ := block_in_range h hij
      exact ⟨n, hn.trans ht⟩

/-- All positive differences are in the sequence, including one-term blocks. -/
theorem positive_difference (h : Greedy a S) {i j : ℕ} (hij : i < j) :
    ∃ n, a n = S j - S i := by
  by_cases hj : j = i + 1
  · subst j
    refine ⟨i, ?_⟩
    have hs := h.step i
    omega
  · exact block_in_range h (by omega)

/-- The fixed-length block sums strictly increase with the starting index. -/
theorem block_strictMono (h : Greedy a S) {d : ℕ} (hd : 0 < d) :
    StrictMono (fun j : ℕ => S (j + d) - S j) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := h.step (j + d)
  have h2 := h.step j
  have ha := h.increasing (show j < j + d by omega)
  have hm := (prefix_strict h).monotone (show j ≤ j + d by omega)
  have hm' := (prefix_strict h).monotone (show j + 1 ≤ j + 1 + d by omega)
  have he : j + 1 + d = j + d + 1 := by omega
  change S (j + d) - S j < S (j + 1 + d) - S (j + 1)
  rw [he] at hm' ⊢
  omega

/-- The uniqueness used for each fixed pair of small endpoints and lag. -/
theorem fixed_lag_unique (h : Greedy a S) {d j j' : ℕ} (hd : 0 < d)
    (he : S (j + d) - S j = S (j' + d) - S j') : j = j' :=
  (block_strictMono h hd).injective he

/-- A block with all spacings at least T has sum at least d*T. -/
theorem block_lower (h : Greedy a S) {j T : ℕ} (hT : T ≤ a j) (d : ℕ) :
    S j + d * T ≤ S (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hspacing : T ≤ a (j + d) :=
      le_trans hT (h.increasing.monotone (show j ≤ j + d by omega))
    calc
      S j + (d + 1) * T = (S j + d * T) + T := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      _ ≤ S (j + d) + a (j + d) := Nat.add_le_add ih hspacing
      _ = S (j + (d + 1)) := by
        simpa only [Nat.add_assoc] using (h.step (j + d)).symm

/-- A collision bounds the separation of its two large endpoints. -/
theorem collision_lag_bound (h : Greedy a S) {i i' j d T M : ℕ}
    (hi : i ≤ i') (hiM : i' ≤ M) (hT : T ≤ a j)
    (hc : S (j + d) - S j = S i' - S i) : d * T ≤ S M := by
  have hl := block_lower h hT d
  have hm := (prefix_strict h).monotone hiM
  omega

/-- The algebraic part of the elementary local-density bootstrap. -/
theorem elementary_threshold (p : ℝ) (hp : 0 < p) :
    1 / p < 1 / (p + 1) + 1 / (p + 2) ↔ 2 < p ^ 2 := by
  have h1 : 0 < p + 1 := by linarith
  have h2 : 0 < p + 2 := by linarith
  have hden : 0 < p * (p + 1) * (p + 2) := by positivity
  have hid : 1 / (p + 1) + 1 / (p + 2) - 1 / p =
      (p ^ 2 - 2) / (p * (p + 1) * (p + 2)) := by
    field_simp [ne_of_gt hp, ne_of_gt h1, ne_of_gt h2] <;> ring
  constructor
  · intro h
    have hh := sub_pos.mpr h
    rw [hid] at hh
    have hn := (lt_div_iff₀ hden).mp hh
    linarith
  · intro h
    apply sub_pos.mp
    rw [hid]
    exact div_pos (sub_pos.mpr h) hden

/-- General moment-bootstrap threshold: algebra only, not the counting proof. -/
theorem moment_threshold (p q e : ℝ) (hp : 0 < p) (hq : 0 < q)
    (he : 0 < e) :
    1 / p < 1 / (p + 1) + (q * p + 1) / ((p + 1) * (q * p + e)) ↔
      0 < q * p ^ 2 - (q - 1) * p - e := by
  have h1 : 0 < p + 1 := by linarith
  have h2 : 0 < q * p + e := by positivity
  have hden : 0 < p * (p + 1) * (q * p + e) := by positivity
  have hid : 1 / (p + 1) + (q * p + 1) / ((p + 1) * (q * p + e)) - 1 / p =
      (q * p ^ 2 - (q - 1) * p - e) / (p * (p + 1) * (q * p + e)) := by
    field_simp [ne_of_gt hp, ne_of_gt h1, ne_of_gt h2] <;> ring
  constructor
  · intro h
    have hh := sub_pos.mpr h
    rw [hid] at hh
    have hn := (lt_div_iff₀ hden).mp hh
    linarith
  · intro h
    apply sub_pos.mp
    rw [hid]
    exact div_pos h hden

/-- Exact positive root of the polynomial for Bloom's moment exponent. -/
theorem bloom_root :
    let p : ℝ := (5 + Real.sqrt 517) / 20
    2 * p ^ 2 - p - (123 / 50 : ℝ) = 0 := by
  dsimp
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 517 by norm_num)
  nlinarith [hs]

-- Target statements only: these are definitions of propositions, not proofs.
-- The use of n+1 handles the zero-based indexing convention.
def ElementaryTarget (a : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (a n : ℝ) ≤ C * Real.rpow ((n : ℝ) + 1) (Real.sqrt 2 + ε)

def EnergyTarget (a : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (a n : ℝ) ≤ C * Real.rpow ((n : ℝ) + 1) ((5 + Real.sqrt 517) / 20 + ε)

#print axioms fixed_point
#print axioms fixed_lag_unique
#print axioms collision_lag_bound
#print axioms elementary_threshold
#print axioms moment_threshold
#print axioms bloom_root


/-! ## Part II. Finite collision counting (new, not yet run in Lean) -/

set_option maxHeartbeats 1000000

/-- Candidate representations: `u` selects a large prefix index L+u,
    and `i` selects a small prefix index i. -/
def blockPairs (J M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range J).product (Finset.range (M + 1))

def blockDiff (S : ℕ → ℕ) (L : ℕ) (p : ℕ × ℕ) : ℕ :=
  S (L + p.1) - S p.2

def blockValues (S : ℕ → ℕ) (L J M : ℕ) : Finset ℕ :=
  (blockPairs J M).image (blockDiff S L)

lemma blockPairs_mem {J M : ℕ} {p : ℕ × ℕ} :
    p ∈ blockPairs J M ↔ p.1 < J ∧ p.2 ≤ M := by
  simp [blockPairs, Nat.lt_succ_iff]

/-- A collision at a strictly earlier large endpoint fixes a positive lag. -/
lemma collision_data (h : Greedy a S) {L J M T : ℕ}
    (hML : M < L) (hT : T ≤ a L) (hTpos : 0 < T)
    {p q : ℕ × ℕ} (hp : p ∈ blockPairs J M)
    (hq : q ∈ blockPairs J M) (hlt : q.1 < p.1)
    (heq : blockDiff S L q = blockDiff S L p) :
    0 < p.1 - q.1 ∧ p.1 - q.1 ≤ S M / T ∧
    S (L + q.1 + (p.1 - q.1)) - S (L + q.1) = S p.2 - S q.2 := by
  have hp' := blockPairs_mem.mp hp
  have hq' := blockPairs_mem.mp hq
  have hs := prefix_strict h
  have hp_le := hs.monotone (show p.2 ≤ L + p.1 by omega)
  have hq_le := hs.monotone (show q.2 ≤ L + q.1 by omega)
  have hbig := hs (show L + q.1 < L + p.1 by omega)
  change S (L + q.1) - S q.2 = S (L + p.1) - S p.2 at heq
  have hsmall : q.2 ≤ p.2 := by
    by_contra hn
    have hbad := hs (show p.2 < q.2 by omega)
    omega
  have hind : L + q.1 + (p.1 - q.1) = L + p.1 := by omega
  have hc : S (L + q.1 + (p.1 - q.1)) - S (L + q.1) =
      S p.2 - S q.2 := by
    rw [hind]
    omega
  have hT' : T ≤ a (L + q.1) :=
    le_trans hT (h.increasing.monotone (by omega))
  have hlag : (p.1 - q.1) * T ≤ S M :=
    collision_lag_bound h hsmall hp'.2 hT' hc
  exact ⟨by omega, (Nat.le_div_iff_mul_le hTpos).2 hlag, hc⟩

/-- The complete elementary finite collision bound.

Each distinct value is represented by at most one pair with no earlier
large endpoint. Every other pair is encoded by its two small endpoints
and the positive lag to an earlier representation. Fixed-lag uniqueness
makes that encoding injective. The extra +1 in the lag range permits zero,
which only weakens the bound by an immaterial endpoint term. -/
theorem finite_collision_count (h : Greedy a S) (L J M T : ℕ)
    (hML : M < L) (hT : T ≤ a L) (hTpos : 0 < T) :
    J * (M + 1) ≤ (blockValues S L J M).card +
      (M + 1) * ((M + 1) * (S M / T + 1)) := by
  classical
  let P := blockPairs J M
  let f := blockDiff S L
  let earlier : (ℕ × ℕ) → Prop := fun p =>
    ∃ q ∈ P, q.1 < p.1 ∧ f q = f p
  let w : (ℕ × ℕ) → (ℕ × ℕ) := fun p =>
    if hp : earlier p then Classical.choose hp else (0, 0)
  have hw : ∀ p, earlier p → w p ∈ P ∧ (w p).1 < p.1 ∧ f (w p) = f p := by
    intro p hp
    simpa [w, dif_pos hp] using (Classical.choose_spec hp)
  let key : (ℕ × ℕ) → ℕ × ℕ × ℕ := fun p =>
    (p.2, (w p).2, p.1 - (w p).1)
  let K := (Finset.range (M + 1)).product
    ((Finset.range (M + 1)).product (Finset.range (S M / T + 1)))
  have hbad : (P.filter earlier).card ≤ K.card := by
    apply Finset.card_le_card_of_injOn key
    · intro p hp
      change p ∈ P.filter earlier at hp
      have hp' := Finset.mem_filter.mp hp
      have hw' := hw p hp'.2
      have hpb := blockPairs_mem.mp (show p ∈ blockPairs J M from hp'.1)
      have hwb := blockPairs_mem.mp (show w p ∈ blockPairs J M from hw'.1)
      have hd := collision_data h (J := J) hML hT hTpos hp'.1 hw'.1 hw'.2.1 hw'.2.2
      have hfirst : p.2 ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (by omega)
      have hsecond : (w p).2 ∈ Finset.range (M + 1) :=
        Finset.mem_range.mpr (by omega)
      have hthird : p.1 - (w p).1 ∈ Finset.range (S M / T + 1) :=
        Finset.mem_range.mpr (by omega)
      change (p.2, (w p).2, p.1 - (w p).1) ∈
        (Finset.range (M + 1)).product
          ((Finset.range (M + 1)).product (Finset.range (S M / T + 1)))
      exact Finset.mem_product.mpr ⟨hfirst, Finset.mem_product.mpr ⟨hsecond, hthird⟩⟩
    · intro p hp q hq heq
      change p ∈ P.filter earlier at hp
      change q ∈ P.filter earlier at hq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hwp := hw p hp'.2
      have hwq := hw q hq'.2
      have hdp := collision_data h (J := J) hML hT hTpos hp'.1 hwp.1 hwp.2.1 hwp.2.2
      have hdq := collision_data h (J := J) hML hT hTpos hq'.1 hwq.1 hwq.2.1 hwq.2.2
      have hsmall1 : p.2 = q.2 := congrArg Prod.fst heq
      have hsmall2 : (w p).2 = (w q).2 := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) heq
      have hlag : p.1 - (w p).1 = q.1 - (w q).1 :=
        congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) heq
      have he : S (L + (w p).1 + (p.1 - (w p).1)) - S (L + (w p).1) =
          S (L + (w q).1 + (p.1 - (w p).1)) - S (L + (w q).1) := by
        rw [hdp.2.2, hlag, hdq.2.2, hsmall1, hsmall2]
      have hstart := fixed_lag_unique h hdp.1 he
      apply Prod.ext
      · omega
      · exact hsmall1
  have hgood : (P.filter (fun p => ¬ earlier p)).card ≤ (P.image f).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      change p ∈ P.filter (fun p => ¬ earlier p) at hp
      exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
    · intro p hp q hq heq
      change p ∈ P.filter (fun p => ¬ earlier p) at hp
      change q ∈ P.filter (fun p => ¬ earlier p) at hq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hfirst : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with hlt | he | hgt
        · exact False.elim (hq'.2 ⟨p, hp'.1, hlt, heq⟩)
        · exact he
        · exact False.elim (hp'.2 ⟨q, hq'.1, hgt, heq.symm⟩)
      have hpb := blockPairs_mem.mp (show p ∈ blockPairs J M from hp'.1)
      have hqb := blockPairs_mem.mp (show q ∈ blockPairs J M from hq'.1)
      have hs := prefix_strict h
      have hp_le := hs.monotone (show p.2 ≤ L + p.1 by omega)
      have hq_le := hs.monotone (show q.2 ≤ L + q.1 by omega)
      change S (L + p.1) - S p.2 = S (L + q.1) - S q.2 at heq
      rw [hfirst] at heq hp_le
      have hsecond : S p.2 = S q.2 := by omega
      exact Prod.ext hfirst (hs.injective hsecond)
  have hpart := Finset.card_filter_add_card_filter_not (s := P) earlier
  have hPcard : P.card = J * (M + 1) := by simp [P, blockPairs, Finset.card_product]
  have hKcard : K.card = (M + 1) * ((M + 1) * (S M / T + 1)) := by
    simp [K, Finset.card_product]
  change (P.filter earlier).card ≤ K.card at hbad
  change (P.filter (fun p => ¬ earlier p)).card ≤ (P.image f).card at hgood
  change J * (M + 1) ≤ (P.image f).card +
      (M + 1) * ((M + 1) * (S M / T + 1))
  omega

/-! ## Part III. Local counting and inversion -/

/-- Number of actual sequence terms in [x/2,x], with exact integer endpoints.
`n+1 ≤ a n` guarantees that the finite index range is exhaustive. -/
def localCount (a : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun n => x ≤ 2 * a n ∧ a n ≤ x)).card

lemma localCount_le_at_term (h : Greedy a S) (n : ℕ) :
    localCount a (a n) ≤ n + 1 := by
  classical
  unfold localCount
  rw [← Finset.card_range (n + 1)]
  apply Finset.card_le_card
  intro k hk
  have hkn : a k ≤ a n := (Finset.mem_filter.mp hk).2.2
  have hle : k ≤ n := by
    by_contra hc
    have hl := h.increasing (show n < k by omega)
    omega
  exact Finset.mem_range.mpr (by omega)

/-- All the selected differences are distinct members of the local window. -/
theorem blockValues_le_localCount (h : Greedy a S) {L J M x : ℕ}
    (hML : M < L) (hhi : ∀ u < J, S (L + u) ≤ x)
    (hlo : ∀ u < J, x ≤ 2 * (S (L + u) - S M)) :
    (blockValues S L J M).card ≤ localCount a x := by
  classical
  let Q := (Finset.range (x + 1)).filter (fun n => x ≤ 2 * a n ∧ a n ≤ x)
  change (blockValues S L J M).card ≤ Q.card
  apply Finset.card_le_card_of_surjOn a
  intro t ht
  change t ∈ (blockPairs J M).image (blockDiff S L) at ht
  obtain ⟨p, hp, hpt⟩ := Finset.mem_image.mp ht
  have hp' := blockPairs_mem.mp hp
  have hj : p.2 < L + p.1 := by omega
  obtain ⟨n, hn⟩ := positive_difference h hj
  have he : a n = t := hn.trans hpt
  have hsM := (prefix_strict h).monotone hp'.2
  have ht_hi := hhi p.1 hp'.1
  have ht_lo := hlo p.1 hp'.1
  change S (L + p.1) - S p.2 = t at hpt
  have hnhi : a n ≤ x := by omega
  have hnlo : x ≤ 2 * a n := by omega
  have hnidx := term_lower h n
  refine ⟨n, ?_, he⟩
  change n ∈ Q
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnlo, hnhi⟩

/-- A concrete, finite version of the counting step used in the paper. -/
theorem finite_local_bound (h : Greedy a S) {L J M T x : ℕ}
    (hML : M < L) (hT : T ≤ a L) (hTpos : 0 < T)
    (hhi : ∀ u < J, S (L + u) ≤ x)
    (hlo : ∀ u < J, x ≤ 2 * (S (L + u) - S M)) :
    J * (M + 1) ≤ localCount a x +
      (M + 1) * ((M + 1) * (S M / T + 1)) := by
  have h1 := finite_collision_count h L J M T hML hT hTpos
  have h2 := blockValues_le_localCount h hML hhi hlo
  omega

/-- Local power lower bound, with constants and cutoff quantified explicitly. -/
def LocalPower (a : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 1 ≤ x →
    c * Real.rpow (x : ℝ) (1 / p) ≤ (localCount a x : ℝ)

/-- Global growth upper bound (zero-based indexing). -/
def GlobalPower (a : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (a n : ℝ) ≤ C * Real.rpow ((n : ℝ) + 1) p

lemma localPower_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hP : LocalPower a p) : LocalPower a q := by
  obtain ⟨c, hc, X, hX⟩ := hP
  refine ⟨c, hc, X, ?_⟩
  intro x hx hx1
  have hxr : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hexp : 1 / q ≤ 1 / p := one_div_le_one_div_of_le hp hpq
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hxr hexp) hc.le) (hX x hx hx1)

/-- Local density implies the corresponding global upper bound. -/
theorem global_of_local (h : Greedy a S) {p : ℝ} (hp : 0 < p)
    (hP : LocalPower a p) : GlobalPower a p := by
  obtain ⟨c, hc, X, hX⟩ := hP
  let C : ℝ := max ((X : ℝ) + 1) (1 / Real.rpow c p)
  have hcPow : 0 < Real.rpow c p := Real.rpow_pos_of_pos hc p
  have hXnonneg : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hXpos : 0 < (X : ℝ) + 1 := by linarith
  have hC : 0 < C := lt_of_lt_of_le hXpos (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n
  have ha1 := term_lower h n
  have ha_pos : (0 : ℝ) ≤ a n := by positivity
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hnpow : 0 < Real.rpow ((n : ℝ) + 1) p :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hn1) p
  by_cases hlarge : X ≤ a n
  · have hloc := hX (a n) hlarge (by omega)
    have hcnt : (localCount a (a n) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast localCount_le_at_term h n
    have hpow : Real.rpow (a n : ℝ) (1 / p) ≤ ((n : ℝ) + 1) / c :=
      (le_div_iff₀ hc).2 (by simpa only [mul_comm] using le_trans hloc hcnt)
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg ha_pos _) hpow hp.le
    have hexp : (1 / p) * p = 1 := by field_simp [ne_of_gt hp]
    rw [← Real.rpow_mul ha_pos, hexp, Real.rpow_one,
      Real.div_rpow hn_pos hc.le] at hh
    calc
      (a n : ℝ) ≤ Real.rpow ((n : ℝ) + 1) p / Real.rpow c p := hh
      _ = (1 / Real.rpow c p) * Real.rpow ((n : ℝ) + 1) p := by ring
      _ ≤ C * Real.rpow ((n : ℝ) + 1) p :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnpow.le
  · have hsmall : (a n : ℝ) ≤ (X : ℝ) + 1 := by
      have hh : a n ≤ X + 1 := by omega
      exact_mod_cast hh
    have hone : 1 ≤ Real.rpow ((n : ℝ) + 1) p := by
      calc
        (1 : ℝ) = Real.rpow 1 p := (Real.one_rpow p).symm
        _ ≤ Real.rpow ((n : ℝ) + 1) p := Real.rpow_le_rpow (by norm_num) hn1 hp.le
    calc
      (a n : ℝ) ≤ (X : ℝ) + 1 := hsmall
      _ ≤ C := le_max_left _ _
      _ ≤ C * Real.rpow ((n : ℝ) + 1) p := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hC.le

/-! ## Part IV. The exponent iteration, including the epsilon loss -/

/-- Reciprocal of the local-density exponent obtained from the elementary
collision-counting estimate. -/
noncomputable def elementaryStep (p : ℝ) : ℝ := (p + 1) * (p + 2) / (2 * p + 3)

/-- Exact bridge between the two forms of the improvement condition. -/
lemma elementary_step_iff (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    elementaryStep p < q ↔ 1 / q < 1 / (p + 1) + 1 / (p + 2) := by
  have h1 : 0 < p + 1 := by linarith
  have h2 : 0 < p + 2 := by linarith
  have h3 : 0 < 2 * p + 3 := by linarith
  have hprod : 0 < (p + 1) * (p + 2) := mul_pos h1 h2
  have heq : 1 / (p + 1) + 1 / (p + 2) =
      (2 * p + 3) / ((p + 1) * (p + 2)) := by
    field_simp [ne_of_gt h1, ne_of_gt h2] <;> ring
  rw [heq, elementaryStep, div_lt_iff₀ h3, div_lt_div_iff₀ hq hprod] <;>
    simp only [one_mul, mul_comm]

/-- Abstract finite iteration. No infinite limit or uniform-in-exponent
constant is required. P is any upward-closed exponent property. -/
theorem elementary_iteration (P : ℝ → Prop) (p0 r : ℝ)
    (hr : 1 < r) (hr2 : 2 < r ^ 2) (hP0 : P p0)
    (hmono : ∀ p q, 0 < p → p ≤ q → P p → P q)
    (hp0 : 0 < p0)
    (hstep : ∀ p q, 1 < p → 1 < q → P p → elementaryStep p < q → P q) : P r := by
  by_cases hstart : p0 ≤ r
  · exact hmono p0 r hp0 hstart hP0
  have hrp : r < p0 := lt_of_not_ge hstart
  let d : ℝ := (r ^ 2 - 2) / (2 * (2 * p0 + 3))
  have hden : 0 < 2 * p0 + 3 := by linarith
  have hd : 0 < d := by
    unfold d
    exact div_pos (by linarith) (by positivity)
  have hdeq : 2 * d * (2 * p0 + 3) = r ^ 2 - 2 := by
    dsimp [d]
    field_simp [ne_of_gt hden] <;> ring
  have hgain : ∀ p : ℝ, r ≤ p → p ≤ p0 → elementaryStep p ≤ p - 2 * d := by
    intro p hl hu
    have hpden : 0 < 2 * p + 3 := by linarith
    have hprod : 2 * d * (2 * p + 3) ≤ 2 * d * (2 * p0 + 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsq : r ^ 2 ≤ p ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ p + r by linarith)]
    unfold elementaryStep
    apply (div_le_iff₀ hpden).2
    nlinarith [hdeq, hprod, hsq]
  let v : ℕ → ℝ := fun k => max r (p0 - (k : ℝ) * d)
  have hvlo (k : ℕ) : r ≤ v k := le_max_left _ _
  have hvhi (k : ℕ) : v k ≤ p0 := by
    apply max_le hrp.le
    have hnonneg : 0 ≤ (k : ℝ) * d := by positivity
    linarith
  have hvstep (k : ℕ) : v k - d ≤ v (k + 1) := by
    change max r (p0 - (k : ℝ) * d) - d ≤ max r (p0 - ((k + 1 : ℕ) : ℝ) * d)
    by_cases hh : r ≤ p0 - (k : ℝ) * d
    · rw [max_eq_right hh]
      have hh' : p0 - (k : ℝ) * d - d = p0 - ((k + 1 : ℕ) : ℝ) * d := by
        push_cast
        ring
      rw [hh']
      exact le_max_right _ _
    · rw [max_eq_left (le_of_not_ge hh)]
      exact le_trans (by linarith : r - d ≤ r) (le_max_left _ _)
  have hAll (k : ℕ) : P (v k) := by
    induction k with
    | zero => simpa [v, max_eq_right hrp.le] using hP0
    | succ k ih =>
      apply hstep (v k) (v (k + 1)) (by linarith [hvlo k]) (by linarith [hvlo (k+1)]) ih
      have h1 := hgain (v k) (hvlo k) (hvhi k)
      have h2 := hvstep k
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((p0 - r) / d)
  have hk' := (div_lt_iff₀ hd).mp hk
  have hv : v k = r := by
    change max r (p0 - (k : ℝ) * d) = r
    exact max_eq_left (by linarith)
  simpa only [hv] using hAll k

/-! ## Part V. Exact remaining proof obligations

These are PROPOSITIONS, not axioms and not theorems claimed to be proved.
The final conditional theorem makes them explicit hypotheses.

1. Starter: the published polynomial bound (e.g. Tang's exponent < 1.7)
   implies LocalPower a 10. Indeed S_j ≥ j(j+1)/2, so prefix gaps
   near x are O(x^0.85), yielding L(x) ≫ x^0.15. No density-one
   assumption is needed. Formalizing the published bound is a separate task.

2. Elementary analytic bridge: if LocalPower a p, p>1, then for every
   q>1 with elementaryStep p<q, LocalPower a q.

   Mathematical proof outline (to be converted to Lean):
   a. global_of_local gives a_n=O((n+1)^p); hence S_M=O(M^(p+1)).
   b. At x=a_j the local lower bound gives S_(j+1) ≫ a_j^(1+1/p).
      This implies a_j=O(x^(p/(p+1))) whenever the ending prefix sum
      S_(j+1)≤x. Boundary prefixes are controlled by a_(j+1)≤2*a_j.
   c. In the prefix band [3x/4,x], the sum of the spacings is ≫ x.
      Divide their spacings into O(log x) dyadic ranges. Some consecutive
      block of J large prefix endpoints has minimum spacing T and
      JT ≫ x/log x, J ≫ x^(1/(p+1))/log x. With zero-based indexing,
      choose L at the first selected endpoint. T≤a_L, by monotonicity.
   d. Set M=floor(c*(JT)^(1/(p+2))) with sufficiently small fixed c.
      Then S_M=O(M^(p+1)), M<L and S_M≤x/4. In finite_local_bound,
      the collision term (M+1)^2*(S_M/T+1) is at most J*(M+1)/2,
      for large x, using S_M≪M^(p+1), JT≫x/log x, and M=o(J)
      (for the last estimate, J≫x^(1/(p+1))/log x).
      Hence L(x)≫JM≫x^(1/(p+1)+1/(p+2))/(log x)^C.
   e. Since 1/q is strictly smaller than that exponent, absorb the
      logarithm in the strict power saving, and choose a new cutoff X.

The remaining work is not merely linter cleanup: steps a–e must actually
be connected by Lean proof terms. The code below does not hide them.
-/

def StarterObligation (a : ℕ → ℕ) : Prop := LocalPower a 10

def ElementaryBridge (a : ℕ → ℕ) : Prop :=
  ∀ p q : ℝ, 1 < p → 1 < q → LocalPower a p → elementaryStep p < q → LocalPower a q

/-- The elementary target follows from the two explicit outstanding
obligations. This is NOT the unconditional main theorem. -/
theorem elementary_target_from_bridge (h : Greedy a S)
    (hstart : StarterObligation a) (hbridge : ElementaryBridge a) : ElementaryTarget a := by
  intro ε hε
  let r : ℝ := Real.sqrt 2 + ε
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsn := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by
    by_contra hn
    have hle : Real.sqrt 2 ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1 + Real.sqrt 2 by linarith)]
  have hr : 1 < r := by dsimp [r]; linarith
  have hr2 : 2 < r ^ 2 := by
    dsimp [r]
    nlinarith [mul_pos (show 0 < Real.sqrt 2 by linarith) hε, sq_nonneg ε]
  have hloc : LocalPower a r :=
    elementary_iteration (LocalPower a) 10 r hr hr2 hstart
      (fun p q hp hpq hp' => localPower_mono hp hpq hp') (by norm_num) hbridge
  exact global_of_local h (by linarith : 0 < r) hloc

/-- Stronger candidate: the real moment-bootstrap exponent from the paper. -/
def MomentBridge (a : ℕ → ℕ) (e : ℝ) : Prop :=
  ∀ p q : ℝ, 1 < p → 1 < q → LocalPower a p →
    1 / q < 1 / (p + 1) + (2 * p + 1) / ((p + 1) * (2 * p + e)) →
    LocalPower a q

/-- Full energy-assisted theorem statement, not proved in this file. Its proof
requires the weighted collision bound, Bloom's energy theorem and the
analogous scale selection/iteration with e=123/50+η for all η>0. -/
def EnergyProofObligation (a S : ℕ → ℕ) : Prop := Greedy a S → EnergyTarget a

/-- Actual density-one conjecture, not proved or assumed. -/
def DensityOneTarget (a : ℕ → ℕ) : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1)

#print axioms finite_collision_count
#print axioms blockValues_le_localCount
#print axioms finite_local_bound
#print axioms global_of_local
#print axioms elementary_iteration
#print axioms elementary_target_from_bridge
#check StarterObligation
#check ElementaryBridge
#check EnergyProofObligation
#check DensityOneTarget
#check elementary_target_from_bridge


/-! ## Part VI. General moment iteration and strongest conditional target -/

noncomputable def momentStep (Q E p : ℝ) : ℝ :=
  (p + 1) * (Q * p + E) / (2 * Q * p + E + 1)

lemma moment_step_iff (Q E p q : ℝ) (hQ : 0 < Q) (hE : 0 < E)
    (hp : 0 < p) (hq : 0 < q) :
    momentStep Q E p < q ↔
      1 / q < 1 / (p + 1) + (Q * p + 1) / ((p + 1) * (Q * p + E)) := by
  have h1 : 0 < p + 1 := by linarith
  have h2 : 0 < Q * p + E := by positivity
  have h3 : 0 < 2 * Q * p + E + 1 := by positivity
  have hprod : 0 < (p + 1) * (Q * p + E) := mul_pos h1 h2
  have heq : 1 / (p + 1) + (Q * p + 1) / ((p + 1) * (Q * p + E)) =
      (2 * Q * p + E + 1) / ((p + 1) * (Q * p + E)) := by
    field_simp [ne_of_gt h1, ne_of_gt h2] <;> ring
  rw [heq, momentStep, div_lt_iff₀ h3, div_lt_div_iff₀ hq hprod] <;>
    simp only [one_mul, mul_comm]

/-- General moment iteration, justified by a uniform strict improvement
on the compact interval [r,p0]. The local-density bridge is a hypothesis. -/
theorem moment_iteration (P : ℝ → Prop) (Q E p0 r : ℝ)
    (hQ : 1 ≤ Q) (hE : 0 < E) (hr : 1 < r)
    (hrpoly : 0 < Q * r ^ 2 - (Q - 1) * r - E)
    (hP0 : P p0) (hp0 : 0 < p0)
    (hmono : ∀ p q, 0 < p → p ≤ q → P p → P q)
    (hstep : ∀ p q, 1 < p → 1 < q → P p → momentStep Q E p < q → P q) : P r := by
  by_cases hstart : p0 ≤ r
  · exact hmono p0 r hp0 hstart hP0
  have hrp : r < p0 := lt_of_not_ge hstart
  have hQpos : 0 < Q := by linarith
  let d : ℝ := (Q * r ^ 2 - (Q - 1) * r - E) / (2 * (2 * Q * p0 + E + 1))
  have hden : 0 < 2 * Q * p0 + E + 1 := by positivity
  have hd : 0 < d := by
    unfold d
    exact div_pos hrpoly (by positivity)
  have hdeq : 2 * d * (2 * Q * p0 + E + 1) = Q * r ^ 2 - (Q - 1) * r - E := by
    dsimp [d]
    field_simp [ne_of_gt hden] <;> ring
  have hgain : ∀ p : ℝ, r ≤ p → p ≤ p0 → momentStep Q E p ≤ p - 2 * d := by
    intro p hl hu
    have hp : 0 < p := by linarith
    have hpden : 0 < 2 * Q * p + E + 1 := by positivity
    have hden_le : 2 * Q * p + E + 1 ≤ 2 * Q * p0 + E + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) hQpos.le]
    have hprod : 2 * d * (2 * Q * p + E + 1) ≤ 2 * d * (2 * Q * p0 + E + 1) :=
      mul_le_mul_of_nonneg_left hden_le (by positivity)
    have hcoef : 0 ≤ Q * (p + r) - (Q - 1) := by
      nlinarith [mul_nonneg hQpos.le (show 0 ≤ p + r - 1 by linarith)]
    have hpoly : Q * r ^ 2 - (Q - 1) * r - E ≤ Q * p ^ 2 - (Q - 1) * p - E := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hcoef]
    unfold momentStep
    apply (div_le_iff₀ hpden).2
    nlinarith [hdeq, hprod, hpoly]
  let v : ℕ → ℝ := fun k => max r (p0 - (k : ℝ) * d)
  have hvlo (k : ℕ) : r ≤ v k := le_max_left _ _
  have hvhi (k : ℕ) : v k ≤ p0 := by
    apply max_le hrp.le
    have hnonneg : 0 ≤ (k : ℝ) * d := by positivity
    linarith
  have hvstep (k : ℕ) : v k - d ≤ v (k + 1) := by
    change max r (p0 - (k : ℝ) * d) - d ≤ max r (p0 - ((k + 1 : ℕ) : ℝ) * d)
    by_cases hh : r ≤ p0 - (k : ℝ) * d
    · rw [max_eq_right hh]
      have hh' : p0 - (k : ℝ) * d - d = p0 - ((k + 1 : ℕ) : ℝ) * d := by
        push_cast
        ring
      rw [hh']
      exact le_max_right _ _
    · rw [max_eq_left (le_of_not_ge hh)]
      exact le_trans (by linarith : r - d ≤ r) (le_max_left _ _)
  have hAll (k : ℕ) : P (v k) := by
    induction k with
    | zero => simpa [v, max_eq_right hrp.le] using hP0
    | succ k ih =>
      apply hstep (v k) (v (k + 1)) (by linarith [hvlo k]) (by linarith [hvlo (k+1)]) ih
      have h1 := hgain (v k) (hvlo k) (hvhi k)
      have h2 := hvstep k
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((p0 - r) / d)
  have hk' := (div_lt_iff₀ hd).mp hk
  have hv : v k = r := by
    change max r (p0 - (k : ℝ) * d) = r
    exact max_eq_left (by linarith)
  simpa only [hv] using hAll k

/-- This is the full strongest upper-bound CONCLUSION, conditional on the
explicitly stated analytic moment bridge for every η>0. Neither Bloom's
convex-set theorem nor the analytic bridge has been formally established
in this file. They must not be inferred from a clean axiom audit here. -/
theorem energy_target_from_bridge (h : Greedy a S)
    (hstart : StarterObligation a)
    (hbridge : ∀ η : ℝ, 0 < η → MomentBridge a (123 / 50 + η)) : EnergyTarget a := by
  intro ε hε
  let b : ℝ := (5 + Real.sqrt 517) / 20
  let r : ℝ := b + ε
  have hbroot : 2 * b ^ 2 - b - (123 / 50 : ℝ) = 0 := bloom_root
  have hbsqrt : 15 < Real.sqrt 517 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 517 by norm_num)
    have hsn := Real.sqrt_nonneg 517
    by_contra hn
    have hh : Real.sqrt 517 ≤ 15 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 15 + Real.sqrt 517 by linarith)]
  have hb : 1 < b := by dsimp [b]; linarith
  have hr : 1 < r := by dsimp [r]; linarith
  have hmargin : 0 < 2 * r ^ 2 - r - (123 / 50 : ℝ) := by
    dsimp [r]
    nlinarith [mul_pos hε (show 0 < 4 * b - 1 by linarith), sq_nonneg ε, hbroot]
  let η : ℝ := (2 * r ^ 2 - r - (123 / 50 : ℝ)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let E : ℝ := 123 / 50 + η
  have hE : 0 < E := by dsimp [E]; linarith
  have hrpoly : 0 < 2 * r ^ 2 - (2 - 1) * r - E := by
    dsimp [E, η]
    linarith
  have hstep : ∀ p q : ℝ, 1 < p → 1 < q → LocalPower a p →
      momentStep 2 E p < q → LocalPower a q := by
    intro p q hp hq hloc ht
    apply hbridge η hη p q hp hq hloc
    exact (moment_step_iff 2 E p q (by norm_num) hE (by linarith) (by linarith)).mp ht
  have hloc : LocalPower a r :=
    moment_iteration (LocalPower a) 2 E 10 r (by norm_num) hE hr hrpoly hstart
      (by norm_num) (fun p q hp hpq hp' => localPower_mono hp hpq hp') hstep
  exact global_of_local h (by linarith : 0 < r) hloc

#print axioms moment_iteration
#print axioms energy_target_from_bridge
#check energy_target_from_bridge


/-! ## Part VII. Starting the argument from a published polynomial bound

The goal is to make the only imported growth estimate explicit, rather
than assume a local-density bound as a black box. These additional proof
attempts have not been compiled in the available environment. -/

lemma prefix_ge_index (h : Greedy a S) (n : ℕ) : n ≤ S n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have ha := term_lower h n
    have hs := h.step n
    omega

lemma prefix_quadratic (h : Greedy a S) (n : ℕ) : n ^ 2 ≤ 2 * S n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := term_lower h n
    rw [h.step n]
    calc
      (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      _ ≤ 2 * (S n + a n) := by omega

/-- Sum of d spacings, each bounded above by a real number U. -/
lemma prefix_block_upper_real (h : Greedy a S) (L d : ℕ) (U : ℝ)
    (hU : ∀ k < d, (a (L + k) : ℝ) ≤ U) :
    (S (L + d) : ℝ) ≤ (S L : ℝ) + (d : ℝ) * U := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi := ih (fun k hk => hU k (by omega))
    have ha := hU d (by omega)
    have hs := h.step (L + d)
    have he : L + (d + 1) = L + d + 1 := by omega
    rw [he, hs, Nat.cast_add, Nat.cast_succ]
    nlinarith

/-- An interval of prefix indices supplies distinct actual sequence values. -/
lemma prefix_interval_count (h : Greedy a S) {i j x : ℕ}
    (hi : 0 < i) (hij : i ≤ j)
    (hlo : x ≤ 2 * S i) (hhi : ∀ k < j, S k ≤ x) :
    j - i ≤ localCount a x := by
  classical
  let V := (Finset.range (j - i)).image (fun u => S (i + u))
  have hcard : V.card = j - i := by
    change ((Finset.range (j - i)).image (fun u => S (i + u))).card = j - i
    have hinj : Function.Injective (fun u : ℕ => S (i + u)) := by
      intro u v huv
      have hh := (prefix_strict h).injective huv
      omega
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  rw [← hcard]
  unfold localCount
  apply Finset.card_le_card_of_surjOn a
  intro t ht
  change t ∈ (Finset.range (j - i)).image (fun u => S (i + u)) at ht
  obtain ⟨u, hu, hut⟩ := Finset.mem_image.mp ht
  have hu' := Finset.mem_range.mp hu
  have hj' : i + u < j := by omega
  have hspos : 0 < i + u := by omega
  obtain ⟨n, hn⟩ := positive_difference h (i := 0) hspos
  rw [h.prefix0, Nat.sub_zero] at hn
  have he : a n = t := hn.trans hut
  have hmax := hhi (i + u) hj'
  have hmin := (prefix_strict h).monotone (show i ≤ i + u by omega)
  have ha := term_lower h n
  refine ⟨n, ?_, he⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩

/-- A bound U on all prefix spacings below x implies a finite density
estimate, with just one boundary spacing lost. -/
theorem local_from_prefix_spacing (h : Greedy a S) (x : ℕ) (hx : 0 < x)
    (U : ℝ) (hU : 0 < U)
    (hgap : ∀ k, S k ≤ x → (a k : ℝ) ≤ U) :
    (x : ℝ) / 2 ≤ ((localCount a x : ℝ) + 1) * U := by
  classical
  have hjex : ∃ j, x < S j := ⟨x + 1, by
    have hh := prefix_ge_index h (x + 1)
    omega⟩
  have hiex : ∃ i, x ≤ 2 * S i := ⟨x, by
    have hh := prefix_ge_index h x
    omega⟩
  let j := Nat.find hjex
  let i := Nat.find hiex
  have hj : x < S j := Nat.find_spec hjex
  have hi : x ≤ 2 * S i := Nat.find_spec hiex
  have hjmin : ∀ k < j, S k ≤ x := by
    intro k hk
    have hn := Nat.find_min hjex hk
    omega
  have himin : ∀ k < i, 2 * S k < x := by
    intro k hk
    have hn := Nat.find_min hiex hk
    omega
  have hi0 : 0 < i := by
    by_contra hc
    have he : i = 0 := by omega
    rw [he, h.prefix0] at hi
    omega
  have hij : i ≤ j := by
    by_contra hc
    have hh := himin j (by omega)
    omega
  have hcount := prefix_interval_count h hi0 hij hi hjmin
  have hlow := himin (i - 1) (by omega)
  have hblock := prefix_block_upper_real h (i - 1) (j - (i - 1)) U (fun k hk =>
    hgap (i - 1 + k) (hjmin (i - 1 + k) (by omega)))
  have he : i - 1 + (j - (i - 1)) = j := by omega
  rw [he] at hblock
  have hjr : (x : ℝ) < (S j : ℝ) := by exact_mod_cast hj
  have hir : 2 * (S (i - 1) : ℝ) < (x : ℝ) := by exact_mod_cast hlow
  have hd : j - (i - 1) ≤ localCount a x + 1 := by omega
  have hdr : ((j - (i - 1) : ℕ) : ℝ) ≤ (localCount a x : ℝ) + 1 := by exact_mod_cast hd
  have hmul := mul_le_mul_of_nonneg_right hdr hU.le
  linarith

/-- The starting polynomial estimate a_n ≪ (n+1)^1.7 implies the
uniform prefix-spacing estimate O(x^0.85). -/
theorem prefix_spacing_from_published (h : Greedy a S)
    (hpub : GlobalPower a (17 / 10)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x → ∀ n : ℕ, S n ≤ x →
      (a n : ℝ) ≤ C * Real.rpow (x : ℝ) (17 / 20) := by
  obtain ⟨C, hC, hbound⟩ := hpub
  have h3pow : 0 < Real.rpow 3 (17 / 10) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (17 / 10)
  refine ⟨C * Real.rpow 3 (17 / 10), mul_pos hC h3pow, ?_⟩
  intro x hx n hn
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hn2 : (n : ℝ) ^ 2 ≤ 2 * (x : ℝ) := by
    have hh : n ^ 2 ≤ 2 * x := (prefix_quadratic h n).trans (by omega)
    exact_mod_cast hh
  let y := Real.sqrt (x : ℝ)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = (x : ℝ) := Real.sq_sqrt hx0
  have hy1 : 1 ≤ y := by
    by_contra hc
    have hlt : y < 1 := lt_of_not_ge hc
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + y by linarith)]
  have hny : (n : ℝ) ≤ 2 * y := by
    by_contra hc
    have hlt : 2 * y < (n : ℝ) := lt_of_not_ge hc
    nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < (n : ℝ) + 2 * y by linarith)]
  have hnplus : (n : ℝ) + 1 ≤ 3 * y := by linarith
  have hp0 : Real.rpow ((n : ℝ) + 1) (17 / 10) ≤
      Real.rpow (3 * y) (17 / 10) :=
    Real.rpow_le_rpow (by linarith : 0 ≤ (n : ℝ) + 1) hnplus
      (by norm_num : (0 : ℝ) ≤ 17 / 10)
  have hy_eq : y = Real.rpow (x : ℝ) (1 / 2) := Real.sqrt_eq_rpow _
  have hexp : (1 / 2 : ℝ) * (17 / 10) = 17 / 20 := by norm_num
  have hyPow : Real.rpow y (17 / 10) = Real.rpow (x : ℝ) (17 / 20) := by
    calc
      Real.rpow y (17 / 10) = Real.rpow (Real.rpow (x : ℝ) (1 / 2)) (17 / 10) :=
        congrArg (fun z : ℝ => Real.rpow z (17 / 10)) hy_eq
      _ = Real.rpow (x : ℝ) ((1 / 2) * (17 / 10)) :=
        (Real.rpow_mul hx0 (1 / 2) (17 / 10)).symm
      _ = Real.rpow (x : ℝ) (17 / 20) :=
        congrArg (fun t : ℝ => Real.rpow (x : ℝ) t) hexp
  have hp : Real.rpow ((n : ℝ) + 1) (17 / 10) ≤
      Real.rpow 3 (17 / 10) * Real.rpow (x : ℝ) (17 / 20) := by
    calc
      Real.rpow ((n : ℝ) + 1) (17 / 10) ≤ Real.rpow (3 * y) (17 / 10) := hp0
      _ = Real.rpow 3 (17 / 10) * Real.rpow y (17 / 10) :=
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hy0
      _ = Real.rpow 3 (17 / 10) * Real.rpow (x : ℝ) (17 / 20) :=
        congrArg (fun z : ℝ => Real.rpow 3 (17 / 10) * z) hyPow
  calc
    (a n : ℝ) ≤ C * Real.rpow ((n : ℝ) + 1) (17 / 10) := hbound n
    _ ≤ C * (Real.rpow 3 (17 / 10) * Real.rpow (x : ℝ) (17 / 20)) :=
      mul_le_mul_of_nonneg_left hp hC.le
    _ = (C * Real.rpow 3 (17 / 10)) * Real.rpow (x : ℝ) (17 / 20) := by ring

/-- This proves the local starter from the explicit imported growth bound,
not from an assumption of density one. -/
theorem starter_from_published (h : Greedy a S)
    (hpub : GlobalPower a (17 / 10)) : StarterObligation a := by
  obtain ⟨C, hC, hgap⟩ := prefix_spacing_from_published h hpub
  obtain ⟨X, hX⟩ := exists_nat_gt (Real.rpow (4 * C) (20 / 3))
  have h4C : 0 < 4 * C := mul_pos (by norm_num) hC
  refine ⟨1 / (4 * C), div_pos zero_lt_one h4C, X, ?_⟩
  intro x hx hx1
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
  let U := Real.rpow (x : ℝ) (17 / 20)
  let V := Real.rpow (x : ℝ) (3 / 20)
  have hU : 0 < U := Real.rpow_pos_of_pos hxpos _
  have hV : 0 < V := Real.rpow_pos_of_pos hxpos _
  have hUV : V * U = (x : ℝ) := by
    dsimp [V, U]
    rw [← Real.rpow_add hxpos]
    norm_num [Real.rpow_one]
  have hCpow : Real.rpow (4 * C) (20 / 3) ≤ (x : ℝ) := by
    have hx' : (X : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    exact hX.le.trans hx'
  have hbig := Real.rpow_le_rpow (Real.rpow_nonneg h4C.le _) hCpow
    (show (0 : ℝ) ≤ 3 / 20 by norm_num)
  rw [← Real.rpow_mul h4C.le] at hbig
  have he : (20 / 3 : ℝ) * (3 / 20) = 1 := by norm_num
  rw [he, Real.rpow_one] at hbig
  change 4 * C ≤ V at hbig
  have hl := local_from_prefix_spacing h x (by omega) (C * U) (mul_pos hC hU)
    (fun n hn => hgap x hx1 n hn)
  have hcancel : V ≤ 2 * C * ((localCount a x : ℝ) + 1) := by
    by_contra hc
    have hlt : 2 * C * ((localCount a x : ℝ) + 1) < V := lt_of_not_ge hc
    nlinarith [mul_pos (sub_pos.mpr hlt) hU, hUV, hl]
  have hlast : V ≤ 4 * C * (localCount a x : ℝ) := by nlinarith
  have hsmall : Real.rpow (x : ℝ) (1 / 10) ≤ V :=
    Real.rpow_le_rpow_of_exponent_le hxR (by norm_num)
  have hden : 0 < 4 * C := h4C
  have hfinish : Real.rpow (x : ℝ) (1 / 10) / (4 * C) ≤ (localCount a x : ℝ) :=
    (div_le_iff₀ hden).2 (by simpa only [mul_comm] using hsmall.trans hlast)
  calc
    (1 / (4 * C)) * Real.rpow (x : ℝ) (1 / 10) =
      Real.rpow (x : ℝ) (1 / 10) / (4 * C) := by ring
    _ ≤ (localCount a x : ℝ) := hfinish

/-! ## Part VIII. A precise finite-scale proof obligation

Instead of treating ElementaryBridge as an opaque statement, it suffices
 to prove the existence of the following finite witnesses. The subsequent
 counting implication is formalized below. For fixed p,q with
 1/q < 1/(p+1)+1/(p+2), the dyadic selection and choice of M described
 in Part V produce these witnesses in the informal argument.
-/

def ScaleSelection (a S : ℕ → ℕ) : Prop :=
  ∀ p q : ℝ, 1 < p → 1 < q → LocalPower a p → elementaryStep p < q →
  ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 1 ≤ x →
    ∃ L J M T : ℕ,
      M < L ∧ T ≤ a L ∧ 0 < T ∧
      (∀ u < J, S (L + u) ≤ x) ∧
      (∀ u < J, x ≤ 2 * (S (L + u) - S M)) ∧
      2 * ((M + 1) * ((M + 1) * (S M / T + 1))) ≤ J * (M + 1) ∧
      c * Real.rpow (x : ℝ) (1 / q) ≤ ((J * (M + 1) : ℕ) : ℝ)

/-- Finite scale witnesses imply the analytic bridge by actual counting. -/
theorem elementary_bridge_from_scales (h : Greedy a S)
    (hscale : ScaleSelection a S) : ElementaryBridge a := by
  intro p q hp hq hP hstep
  obtain ⟨c, hc, X, hX⟩ := hscale p q hp hq hP hstep
  refine ⟨c / 2, by positivity, X, ?_⟩
  intro x hx hx1
  obtain ⟨L, J, M, T, hML, hT, hTpos, hhi, hlo, hsmall, hlarge⟩ := hX x hx hx1
  have hcnt := finite_local_bound h hML hT hTpos hhi hlo
  have htwice : J * (M + 1) ≤ 2 * localCount a x := by omega
  have hr : ((J * (M + 1) : ℕ) : ℝ) ≤ 2 * (localCount a x : ℝ) := by exact_mod_cast htwice
  linarith [le_trans hlarge hr]

/-- Full elementary upper-bound conclusion with the published estimate and
exact remaining finite-scale construction listed as hypotheses.
The second hypothesis is not yet machine-proved. -/
theorem elementary_from_published_and_scales (h : Greedy a S)
    (hpub : GlobalPower a (17 / 10)) (hscale : ScaleSelection a S) : ElementaryTarget a :=
  elementary_target_from_bridge h (starter_from_published h hpub) (elementary_bridge_from_scales h hscale)

#print axioms local_from_prefix_spacing
#print axioms prefix_spacing_from_published
#print axioms starter_from_published
#print axioms elementary_bridge_from_scales
#print axioms elementary_from_published_and_scales
#check ScaleSelection
#check elementary_from_published_and_scales

/-! ## Part IX. Scale selection: prefix-sum estimates

New V5 proof attempts. The V4 declarations above are unchanged. The user's
V4 output reported clean axiom audits; these additional lemmas are untested.
The full dyadic block selection and choice of M are still to be formalized.
-/

open scoped BigOperators

/-- Exact summation identity for the prefix function. -/
lemma prefix_eq_sum_real (h : Greedy a S) (n : ℕ) :
    (S n : ℝ) = ∑ k ∈ Finset.range n, (a k : ℝ) := by
  induction n with
  | zero => simp [h.prefix0]
  | succ n ih =>
    rw [h.step n, Nat.cast_add, Finset.sum_range_succ, ih]

/-- A one-step bound obtained from the admissible sum of the previous two terms. -/
lemma term_next_le_double (h : Greedy a S) (n : ℕ) : a (n + 1) ≤ 2 * a n := by
  cases n with
  | zero => simp [h.seed0, h.seed1]
  | succ k =>
    have hs1 := h.step k
    have hs2 := h.step (k + 1)
    have hsum : S (k + 1 + 1) - S k = a k + a (k + 1) := by omega
    have hpos := term_lower h k
    have hprev : k + 1 + 1 - 1 = k + 1 := by omega
    have hc : a (k + 1 + 1) ≤ a k + a (k + 1) :=
      h.minimal (k + 1 + 1) (a k + a (k + 1)) k (k + 1 + 1)
        (by omega) (by omega) (by omega) hsum (by rw [hprev]; omega)
    have hmono := h.increasing.monotone (show k ≤ k + 1 by omega)
    omega

/-- Prefix sums just after a given index cannot jump by more than a factor 3. -/
lemma prefix_next_le_triple (h : Greedy a S) {n : ℕ} (hn : 0 < n) :
    S (n + 1) ≤ 3 * S n := by
  have he : n - 1 + 1 = n := by omega
  have hprev := h.step (n - 1)
  have ha := term_next_le_double h (n - 1)
  rw [he] at hprev ha
  have hnext := h.step n
  omega

/-- Local terms at the value a n are all contained in the first n+1 terms. -/
lemma local_index_subset (h : Greedy a S) (n : ℕ) :
    (Finset.range (a n + 1)).filter (fun k => a n ≤ 2 * a k ∧ a k ≤ a n)
      ⊆ Finset.range (n + 1) := by
  intro k hk
  have hkn : a k ≤ a n := (Finset.mem_filter.mp hk).2.2
  have hle : k ≤ n := by
    by_contra hc
    have hl := h.increasing (show n < k by omega)
    omega
  exact Finset.mem_range.mpr (by omega)

/-- Each of the localCount terms at a n contributes at least a n/2 to S(n+1). -/
lemma prefix_ge_local_mass (h : Greedy a S) (n : ℕ) :
    ((localCount a (a n) : ℕ) : ℝ) * (a n : ℝ) / 2 ≤ (S (n + 1) : ℝ) := by
  classical
  let Q := (Finset.range (a n + 1)).filter (fun k => a n ≤ 2 * a k ∧ a k ≤ a n)
  have hsub : Q ⊆ Finset.range (n + 1) := local_index_subset h n
  have hsum : (∑ k ∈ Q, (a k : ℝ)) ≤ ∑ k ∈ Finset.range (n + 1), (a k : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Nat.cast_nonneg (a k))
  have hlo : (∑ k ∈ Q, (a n : ℝ) / 2) ≤ ∑ k ∈ Q, (a k : ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hh : a n ≤ 2 * a k := (Finset.mem_filter.mp (show k ∈ Q from hk)).2.1
    have hr : (a n : ℝ) ≤ 2 * (a k : ℝ) := by exact_mod_cast hh
    linarith
  rw [← prefix_eq_sum_real h (n + 1)] at hsum
  rw [Finset.sum_const, nsmul_eq_mul] at hlo
  have hcard : Q.card = localCount a (a n) := rfl
  rw [hcard] at hlo
  calc
    ((localCount a (a n) : ℕ) : ℝ) * (a n : ℝ) / 2 =
        (localCount a (a n) : ℝ) * ((a n : ℝ) / 2) := by ring
    _ ≤ ∑ k ∈ Q, (a k : ℝ) := hlo
    _ ≤ (S (n + 1) : ℝ) := hsum

/-- The local power assumption forces the prefix to contain at least
c/2 times a_n^(1+1/p) mass once a_n passes the local cutoff. -/
lemma prefix_lower_from_local (h : Greedy a S) {p : ℝ} (hP : LocalPower a p) :
    ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ n : ℕ, X ≤ a n →
      c * Real.rpow (a n : ℝ) (1 + 1 / p) ≤ (S (n + 1) : ℝ) := by
  obtain ⟨c, hc, X, hX⟩ := hP
  refine ⟨c / 2, by positivity, X, ?_⟩
  intro n hn
  have ha1 := term_lower h n
  have ha : 0 < (a n : ℝ) := by exact_mod_cast (show 0 < a n by omega)
  have hloc := hX (a n) hn (by omega)
  have hmul := mul_le_mul_of_nonneg_right hloc (show 0 ≤ (a n : ℝ) / 2 by positivity)
  have hmass := prefix_ge_local_mass h n
  have hpow : Real.rpow (a n : ℝ) (1 + 1 / p) =
      (a n : ℝ) * Real.rpow (a n : ℝ) (1 / p) := by
    calc
      Real.rpow (a n : ℝ) (1 + 1 / p) =
          Real.rpow (a n : ℝ) 1 * Real.rpow (a n : ℝ) (1 / p) :=
        Real.rpow_add ha 1 (1 / p)
      _ = (a n : ℝ) * Real.rpow (a n : ℝ) (1 / p) :=
        congrArg (fun v : ℝ => v * Real.rpow (a n : ℝ) (1 / p)) (Real.rpow_one _)
  rw [hpow]
  calc
    c / 2 * ((a n : ℝ) * Real.rpow (a n : ℝ) (1 / p)) =
        (c * Real.rpow (a n : ℝ) (1 / p)) * ((a n : ℝ) / 2) := by ring
    _ ≤ (localCount a (a n) : ℝ) * ((a n : ℝ) / 2) := hmul
    _ ≤ (S (n + 1) : ℝ) := by linarith [hmass]

/-- Local power control also gives a polynomial upper bound for small prefixes. -/
lemma prefix_upper_from_local (h : Greedy a S) {p : ℝ} (hp : 0 < p)
    (hP : LocalPower a p) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      (S M : ℝ) ≤ C * Real.rpow ((M : ℝ) + 1) (p + 1) := by
  obtain ⟨C, hC, hbound⟩ := global_of_local h hp hP
  refine ⟨C, hC, ?_⟩
  intro M
  let z : ℝ := (M : ℝ) + 1
  have hz : 0 < z := by dsimp [z]; positivity
  have hM : (M : ℝ) ≤ z := by dsimp [z]; linarith
  have hU : 0 ≤ C * Real.rpow z p := mul_nonneg hC.le (Real.rpow_nonneg hz.le _)
  have hb : ∀ k < M, (a (0 + k) : ℝ) ≤ C * Real.rpow z p := by
    intro k hk
    rw [Nat.zero_add]
    have hle : (k : ℝ) + 1 ≤ z := by
      have hh : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk.le
      dsimp [z]
      linarith
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    exact (hbound k).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hk0 hle hp.le) hC.le)
  have hh := prefix_block_upper_real h 0 M (C * Real.rpow z p) hb
  rw [Nat.zero_add, h.prefix0, Nat.cast_zero, zero_add] at hh
  calc
    (S M : ℝ) ≤ (M : ℝ) * (C * Real.rpow z p) := hh
    _ ≤ z * (C * Real.rpow z p) := mul_le_mul_of_nonneg_right hM hU
    _ = C * (Real.rpow z p * Real.rpow z 1) := by
      have hone : Real.rpow z 1 = z := Real.rpow_one z
      rw [hone]
      ring
    _ = C * Real.rpow z (p + 1) :=
      congrArg (fun v : ℝ => C * v) (Real.rpow_add hz p 1).symm

#print axioms prefix_eq_sum_real
#print axioms term_next_le_double
#print axioms prefix_next_le_triple
#print axioms prefix_ge_local_mass
#print axioms prefix_lower_from_local
#print axioms prefix_upper_from_local
#check elementary_from_published_and_scales

/-! ## Part X. Dyadic suffix selection, using natural-number arithmetic.
These are new, uncompiled proof attempts. -/

lemma prefix_block_upper_nat (h : Greedy a S) (L d U : ℕ)
    (hU : ∀ k < d, a (L + k) ≤ U) :
    S (L + d) ≤ S L + d * U := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hi := ih (fun k hk => hU k (by omega))
    have ha := hU d (by omega)
    have hs := h.step (L + d)
    rw [show L + (d + 1) = L + d + 1 by omega, hs, Nat.add_mul]
    omega

/-- If every suffix rectangle has area at most B, the mass of an
interval of length at most 2^k is at most (k+1)*B. -/
lemma suffix_mass_bound (h : Greedy a S) (k : ℕ) :
    ∀ L N B : ℕ, N ≤ 2^k →
      (∀ i < N, (N-i) * a (L+i) ≤ B) →
      S (L+N) - S L ≤ (k+1)*B := by
  induction k with
  | zero =>
    intro L N B hN hB
    simp at hN
    have hn : N = 0 ∨ N = 1 := by omega
    rcases hn with rfl | rfl
    · simp
    · have hb := hB 0 (by omega)
      simp at hb
      rw [h.step L]
      simpa using hb
  | succ k ih =>
    intro L N B hN hB
    let m := N / 2
    let r := N - m
    have hm : m ≤ N := by dsimp [m]; omega
    have hr : m+r=N := by dsimp [r]; omega
    have hmr : m ≤ r := by dsimp [m,r]; omega
    have hrpow : r ≤ 2^k := by
      rw [pow_succ] at hN
      dsimp [r,m]
      omega
    have hleft : S (L+m) - S L ≤ B := by
      by_cases hz : m = 0
      · simp [hz]
      · have hmn : m-1 < N := by omega
        have hb := hB (m-1) hmn
        have hmul : m * a (L+(m-1)) ≤ B :=
          (Nat.mul_le_mul_right _ (show m ≤ N-(m-1) by omega)).trans hb
        have hu := prefix_block_upper_nat h L m (a (L+(m-1)))
          (fun i hi => h.increasing.monotone (by omega))
        omega
    have hright := ih (L+m) r B hrpow (by
      intro i hi
      have hb := hB (m+i) (by omega)
      rw [show L+m+i = L+(m+i) by omega]
      rw [show r-i = N-(m+i) by omega]
      exact hb)
    have hs1 := (prefix_strict h).monotone (show L ≤ L+m by omega)
    have hs2 := (prefix_strict h).monotone (show L+m ≤ L+N by omega)
    rw [show L+m+r = L+N by omega] at hright
    rw [show k+1+1 = (k+1)+1 by omega, Nat.add_mul]
    omega

/-- A positive-mass interval contains a suffix rectangle capturing at
least a 1/(k+1) fraction of its mass. -/
lemma exists_large_suffix (h : Greedy a S) {L N k : ℕ}
    (hN : 0 < N) (hk : N ≤ 2^k) :
    ∃ i < N, S (L+N)-S L ≤ (k+1)*((N-i)*a (L+i)) := by
  classical
  let f : ℕ → ℕ := fun i => (N-i)*a (L+i)
  let V := (Finset.range N).image f
  have hV : V.Nonempty := by
    refine ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hN, rfl⟩⟩
  let B := V.max' hV
  have hbmem : B ∈ V := Finset.max'_mem V hV
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (show B ∈ (Finset.range N).image f from hbmem)
  have hbound := suffix_mass_bound h k L N B hk (by
    intro j hj
    exact Finset.le_max' V (f j) (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  rw [← he] at hbound
  exact hbound

#print axioms prefix_block_upper_nat
#print axioms suffix_mass_bound
#print axioms exists_large_suffix


/-! ## Part XI. A large suffix of a high prefix-sum window.
The finite construction below does not require any asymptotic theorem.
The integer U is an upper bound on prefix spacings for S n ≤ x.
-/

theorem high_window_suffix (h : Greedy a S) {x U k : ℕ}
    (hx : 0 < x) (hU : 16 * U ≤ x) (hk : x ≤ 2^k)
    (hgap : ∀ n, S n ≤ x → a n ≤ U) :
    ∃ L J T : ℕ, 0 < J ∧ 0 < T ∧ T = a L ∧
      3*x ≤ 4*S L ∧ S (L+J) ≤ x ∧
      J*T ≤ x ∧ x ≤ 8*((k+1)*(J*T)) := by
  classical
  have hie : ∃ i, 3*x ≤ 4*S i := ⟨x, by
    have hh := prefix_ge_index h x
    omega⟩
  have hje : ∃ j, x < S j := ⟨x+1, by
    have hh := prefix_ge_index h (x+1)
    omega⟩
  let i := Nat.find hie
  let j := Nat.find hje
  have hi : 3*x ≤ 4*S i := Nat.find_spec hie
  have hj : x < S j := Nat.find_spec hje
  have himin : ∀ t < i, 4*S t < 3*x := by
    intro t ht
    have hh := Nat.find_min hie ht
    omega
  have hjmin : ∀ t < j, S t ≤ x := by
    intro t ht
    have hh := Nat.find_min hje ht
    omega
  have hi0 : 0 < i := by
    by_contra hc
    have he : i = 0 := by omega
    rw [he, h.prefix0] at hi
    omega
  have hj0 : 0 < j := by
    by_contra hc
    have he : j = 0 := by omega
    rw [he, h.prefix0] at hj
    omega
  have hprev := himin (i-1) (by omega)
  have hia := hgap (i-1) (by omega)
  have his := h.step (i-1)
  rw [show i-1+1=i by omega] at his
  have hix : S i ≤ x := by omega
  have hji : i < j := by
    by_contra hc
    have hh := (prefix_strict h).monotone (show j ≤ i by omega)
    omega
  have hjpre := hjmin (j-1) (by omega)
  have hja := hgap (j-1) hjpre
  have hjs := h.step (j-1)
  rw [show j-1+1=j by omega] at hjs
  have hij : i ≤ j-1 := by omega
  have hmass : x ≤ 8*(S (j-1)-S i) := by omega
  let N := j-1-i
  have heN : i+N=j-1 := by dsimp [N]; omega
  have hN : 0 < N := by
    by_contra hc
    have hz : N=0 := by omega
    rw [hz, Nat.add_zero] at heN
    rw [← heN, Nat.sub_self] at hmass
    omega
  have hNj : N ≤ j-1 := by dsimp [N]; omega
  have hindex := prefix_ge_index h (j-1)
  have hNk : N ≤ 2^k := by omega
  obtain ⟨t, ht, hsuf⟩ := exists_large_suffix h (L:=i) hN hNk
  rw [heN] at hsuf
  let L := i+t
  let J := N-t
  let T := a L
  have hJ : 0 < J := by dsimp [J]; omega
  have hT : 0 < T := by dsimp [T]; have hh := term_lower h L; omega
  have hL : 3*x ≤ 4*S L := by
    have hh := (prefix_strict h).monotone (show i ≤ L by dsimp [L]; omega)
    omega
  have hend : L+J=j-1 := by dsimp [L,J]; omega
  have hEnd : S (L+J) ≤ x := by rw [hend]; exact hjpre
  have harea := block_lower h (j:=L) (T:=T) (show T ≤ a L from le_rfl) J
  have harea1 : J*T ≤ x := by omega
  have hmass2 : x ≤ 8*((k+1)*(J*T)) := by
    change S (j-1)-S i ≤ (k+1)*(J*T) at hsuf
    omega
  exact ⟨L,J,T,hJ,hT,rfl,hL,hEnd,harea1,hmass2⟩

#print axioms high_window_suffix

/-! ## Part XII. Spacing bound from local density. -/

theorem prefix_spacing_from_local (h : Greedy a S) {p : ℝ}
    (hp : 0 < p) (hP : LocalPower a p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x → ∀ n : ℕ, S n ≤ x →
      (a n : ℝ) ≤ C * Real.rpow (x : ℝ) (1 / (1 + 1 / p)) := by
  obtain ⟨c, hc, X, hlow⟩ := prefix_lower_from_local h hP
  let r : ℝ := 1 + 1/p
  let t : ℝ := 1/r
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hct : 0 < Real.rpow (3/c) t :=
    Real.rpow_pos_of_pos (div_pos (by norm_num) hc) t
  let C := max ((X : ℝ)+1) (Real.rpow (3/c) t)
  have hC : 0 < C := lt_of_lt_of_le (by positivity : (0:ℝ) < (X:ℝ)+1) (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro x hx n hn
  have hxR : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hx0 : (0:ℝ) ≤ (x:ℝ) := by linarith
  have hxt : 1 ≤ Real.rpow (x:ℝ) t := by
    have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hxR ht.le
    simpa using hh
  change (a n : ℝ) ≤ C * Real.rpow (x:ℝ) t
  have hCbound : C ≤ C * Real.rpow (x:ℝ) t := by
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hxt)]
  by_cases hn0 : n = 0
  · subst n
    rw [h.seed0, Nat.cast_one]
    have hCX : (X:ℝ)+1 ≤ C := le_max_left _ _
    have hX : (0:ℝ) ≤ (X:ℝ) := Nat.cast_nonneg _
    exact (show (1:ℝ) ≤ C by linarith).trans hCbound
  by_cases hnX : X ≤ a n
  · have hprefix := hlow n hnX
    change c * Real.rpow (a n:ℝ) r ≤ (S (n+1):ℝ) at hprefix
    have htriple := prefix_next_le_triple h (show 0 < n by omega)
    have htr : (S (n+1):ℝ) ≤ 3*(x:ℝ) := by
      exact_mod_cast (show S (n+1) ≤ 3*x by omega)
    have hpow : Real.rpow (a n:ℝ) r ≤ (3/c)*(x:ℝ) := by
      have hdiv : Real.rpow (a n:ℝ) r ≤ (3*(x:ℝ))/c :=
        (le_div_iff₀ hc).2 (by nlinarith [hprefix, htr])
      calc
        _ ≤ (3*(x:ℝ))/c := hdiv
        _ = (3/c)*(x:ℝ) := by ring
    have hbase : (0:ℝ) ≤ Real.rpow (a n:ℝ) r := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hraised := Real.rpow_le_rpow hbase hpow ht.le
    have hrt : r*t=1 := by dsimp [t]; field_simp [ne_of_gt hr]
    have hleft : Real.rpow (Real.rpow (a n:ℝ) r) t = (a n:ℝ) := by
      calc
        _ = Real.rpow (a n:ℝ) (r*t) := (Real.rpow_mul (Nat.cast_nonneg _) r t).symm
        _ = Real.rpow (a n:ℝ) 1 := congrArg (Real.rpow (a n:ℝ)) hrt
        _ = _ := Real.rpow_one _
    have hright : Real.rpow ((3/c)*(x:ℝ)) t =
        Real.rpow (3/c) t * Real.rpow (x:ℝ) t :=
      Real.mul_rpow (div_nonneg (by norm_num) hc.le) hx0
    change Real.rpow (Real.rpow (a n:ℝ) r) t ≤ Real.rpow ((3/c)*(x:ℝ)) t at hraised
    rw [hleft, hright] at hraised
    exact hraised.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg hx0 _))
  · have haX : (a n:ℝ) ≤ (X:ℝ) := by exact_mod_cast (show a n ≤ X by omega)
    have hCX : (X:ℝ)+1 ≤ C := le_max_left _ _
    exact (show (a n:ℝ) ≤ C by linarith).trans hCbound

#print axioms prefix_spacing_from_local

/-! ## Part XIII. Finite scale construction and absorption of powers.
V7 attempts to discharge ScaleSelection itself. No new assumed theorem.
The published initial bound and the separate energy bridge remain hypotheses.
-/

lemma finite_scale_budget (h : Greedy a S) {x L J M T : ℕ}
    (hx : 0 < x) (hT : T ≤ a L) (hT0 : 0 < T)
    (hhigh : 3*x ≤ 4*S L) (hend : S (L+J) ≤ x)
    (hsmall : 4*S M ≤ x) (harea : 4*(M+1)*S M ≤ J*T)
    (hsize : 4*(M+1) ≤ J) :
    M < L ∧ (∀ u < J, S (L+u) ≤ x) ∧
    (∀ u < J, x ≤ 2*(S (L+u)-S M)) ∧
    2*((M+1)*((M+1)*(S M/T+1))) ≤ J*(M+1) := by
  have hML : M < L := by
    by_contra hn
    have hm := (prefix_strict h).monotone (show L ≤ M by omega)
    omega
  have hhi : ∀ u < J, S (L+u) ≤ x := by
    intro u hu
    exact ((prefix_strict h).monotone (show L+u ≤ L+J by omega)).trans hend
  have hlo : ∀ u < J, x ≤ 2*(S (L+u)-S M) := by
    intro u hu
    have hh := (prefix_strict h).monotone (show L ≤ L+u by omega)
    omega
  have hd : S M/T*T ≤ S M := Nat.div_mul_le_self _ _
  have hd' := Nat.mul_le_mul_left (4*(M+1)) hd
  have hb : (4*(M+1)*(S M/T))*T ≤ J*T := by
    calc
      _ = 4*(M+1)*(S M/T*T) := by ring
      _ ≤ 4*(M+1)*S M := hd'
      _ ≤ J*T := harea
  have hc : 4*(M+1)*(S M/T) ≤ J := by
    by_contra hn
    have hn' : J+1 ≤ 4*(M+1)*(S M/T) := by omega
    have hmul := Nat.mul_le_mul_right T hn'
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hc' : 4*((M+1)*(S M/T)) ≤ J := by
    simpa only [Nat.mul_assoc] using hc
  have hd'' : 2*((M+1)*(S M/T+1)) ≤ J := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨hML,hhi,hlo,?_⟩
  calc
    _ = (M+1)*(2*((M+1)*(S M/T+1))) := by ring
    _ ≤ (M+1)*J := Nat.mul_le_mul_left _ hd''
    _ = J*(M+1) := Nat.mul_comm _ _

/-- Any fixed constant is eventually dominated by a positive power. -/
lemma eventual_const_le_power {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → K ≤ Real.rpow (x:ℝ) d := by
  obtain ⟨X,hX⟩ := exists_nat_gt (Real.rpow K (1/d))
  refine ⟨X,?_⟩
  intro x hx
  have hxR : (X:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hb : Real.rpow K (1/d) ≤ (x:ℝ) := hX.le.trans hxR
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hK _) hb hd.le
  have he : (1/d)*d=1 := by field_simp [ne_of_gt hd]
  calc
    K = Real.rpow K 1 := (Real.rpow_one K).symm
    _ = Real.rpow K ((1/d)*d) := congrArg (Real.rpow K) he.symm
    _ = Real.rpow (Real.rpow K (1/d)) d := Real.rpow_mul hK _ _
    _ ≤ _ := hp

lemma eventual_const_mul_power_le {K u v : ℝ} (hK : 0 ≤ K) (huv : u < v) :
    ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 1 ≤ x →
      K * Real.rpow (x:ℝ) u ≤ Real.rpow (x:ℝ) v := by
  obtain ⟨X,hX⟩ := eventual_const_le_power hK (show 0 < v-u by linarith)
  refine ⟨X,?_⟩
  intro x hx hx1
  have hxpos : (0:ℝ) < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  calc
    _ ≤ Real.rpow (x:ℝ) (v-u) * Real.rpow (x:ℝ) u :=
      mul_le_mul_of_nonneg_right (hX x hx) (Real.rpow_nonneg hxpos.le _)
    _ = Real.rpow (x:ℝ) ((v-u)+u) := (Real.rpow_add hxpos _ _).symm
    _ = _ := congrArg (Real.rpow (x:ℝ)) (by ring)

/-- Dyadic logarithm absorbed into an arbitrarily small positive power. -/
lemma dyadic_log_power (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
      (Nat.log 2 x : ℝ) + 2 ≤ C * Real.rpow (x:ℝ) d := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := 1/(d*Real.log 2)+2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx
  have hxpos : (0:ℝ) < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx1 : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hpN := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
  have hpR : (2:ℝ) ^ (Nat.log 2 x) ≤ (x:ℝ) := by exact_mod_cast hpN
  have hlog := Real.log_le_log (show 0 < (2:ℝ) ^ (Nat.log 2 x) by positivity) hpR
  rw [Real.log_pow] at hlog
  have hlog' : d*((Nat.log 2 x:ℝ)*Real.log 2) ≤ d*Real.log (x:ℝ) :=
    mul_le_mul_of_nonneg_left hlog hd.le
  have hlogpow : Real.log (Real.rpow (x:ℝ) d) = d*Real.log (x:ℝ) :=
    Real.log_rpow hxpos d
  have hlogmax : d*Real.log (x:ℝ) ≤ Real.rpow (x:ℝ) d - 1 := by
    calc
      _ = Real.log (Real.rpow (x:ℝ) d) := hlogpow.symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos d)
  have hprod : (Nat.log 2 x:ℝ)*(d*Real.log 2) ≤ Real.rpow (x:ℝ) d := by
    calc
      _ = d*((Nat.log 2 x:ℝ)*Real.log 2) := by ring
      _ ≤ d*Real.log (x:ℝ) := hlog'
      _ ≤ _ := by linarith
  have hlogdiv := (le_div_iff₀ (mul_pos hd hl2)).2 hprod
  have hone : 1 ≤ Real.rpow (x:ℝ) d := by
    calc
      (1:ℝ) = Real.rpow 1 d := (Real.one_rpow d).symm
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hx1 hd.le
  calc
    _ ≤ Real.rpow (x:ℝ) d / (d*Real.log 2)+2 := by linarith
    _ ≤ Real.rpow (x:ℝ) d / (d*Real.log 2)+2*Real.rpow (x:ℝ) d := by linarith
    _ = _ := by dsimp [C]; ring

/-- A high window with quantitative lower bounds for both its area and length. -/
def WindowPower (a S : ℕ → ℕ) : Prop :=
  ∀ p d : ℝ, 1 < p → 0 < d → LocalPower a p →
    ∃ c : ℝ, 0 < c ∧ ∃ X : ℕ, ∀ x : ℕ, X ≤ x → 1 ≤ x →
      ∃ L J T : ℕ, 0 < T ∧ T ≤ a L ∧ 3*x ≤ 4*S L ∧ S (L+J) ≤ x ∧
      c*Real.rpow (x:ℝ) (1-d) ≤ (J:ℝ)*(T:ℝ) ∧
      c*Real.rpow (x:ℝ) (1/(p+1)-d) ≤ (J:ℝ)

/-- Obtain the quantitative window solely from the previous verified lemmas. -/
theorem window_power_from_local (h : Greedy a S) : WindowPower a S := by
  intro p d hp hd hP
  obtain ⟨A,hA,hgap⟩ := prefix_spacing_from_local h (by linarith) hP
  obtain ⟨B,hB,hlog⟩ := dyadic_log_power d hd
  let t : ℝ := 1/(1+1/p)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    apply (div_lt_iff₀ (show 0 < 1+1/p by positivity)).2
    have hh : 0 < 1/p := by positivity
    linarith
  have htform : t = 1-1/(p+1) := by
    dsimp [t]
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p+1 ≠ 0 := by linarith
    have hden : 1+1/p ≠ 0 := ne_of_gt (by positivity)
    field_simp [hp0,hp1,hden] <;> ring
  obtain ⟨X,hX⟩ := eventual_const_mul_power_le
    (show 0 ≤ 32*A by positivity) ht1
  obtain ⟨Y,hY⟩ := eventual_const_le_power (show (0:ℝ) ≤ 32 by norm_num)
    (show (0:ℝ) < 1 by norm_num)
  let c : ℝ := 1/(8*B*max 1 A)
  have hmaxpos : 0 < max (1:ℝ) A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc : 0 < c := by
    dsimp [c]
    exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) hB) hmaxpos)
  refine ⟨c,hc,max X Y,?_⟩
  intro x hx hx1
  have hxR : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx1
  have hxpos : (0:ℝ) < (x:ℝ) := by linarith
  have hXx : 32*A*Real.rpow (x:ℝ) t ≤ (x:ℝ) := by
    calc
      _ ≤ Real.rpow (x:ℝ) 1 := hX x (le_trans (le_max_left _ _) hx) hx1
      _ = _ := Real.rpow_one _
  have hYx : (32:ℝ) ≤ (x:ℝ) := by
    calc
      _ ≤ Real.rpow (x:ℝ) 1 := hY x (le_trans (le_max_right _ _) hx)
      _ = _ := Real.rpow_one _
  have htPow0 : 0 ≤ Real.rpow (x:ℝ) t := Real.rpow_nonneg hxpos.le _
  let U := Nat.ceil (A*Real.rpow (x:ℝ) t)
  have hUreal : (U:ℝ) < A*Real.rpow (x:ℝ) t+1 :=
    Nat.ceil_lt_add_one (mul_nonneg hA.le htPow0)
  have hU : 16*U ≤ x := by
    have hh : (16:ℝ)*(U:ℝ) ≤ (x:ℝ) := by linarith
    exact_mod_cast hh
  have hgapU : ∀ n, S n ≤ x → a n ≤ U := by
    intro n hn
    have hh := hgap x hx1 n hn
    change (a n:ℝ) ≤ A*Real.rpow (x:ℝ) t at hh
    have hh' := hh.trans (Nat.le_ceil (A*Real.rpow (x:ℝ) t))
    exact_mod_cast hh'
  let k := Nat.log 2 x+1
  have hk : x ≤ 2^k := (Nat.lt_pow_succ_log_self (by norm_num : 1 < (2:ℕ)) x).le
  obtain ⟨L,J,T,hJ,hT,heT,hhigh,hend,harea,hmass⟩ :=
    high_window_suffix h (show 0 < x by omega) hU hk hgapU
  have hSL := (prefix_strict h).monotone (show L ≤ L+J by omega)
  have hTR : (T:ℝ) ≤ A*Real.rpow (x:ℝ) t := by
    rw [heT]
    exact hgap x hx1 L (hSL.trans hend)
  have hmR0 : (x:ℝ) ≤ 8*(((k:ℝ)+1)*((J:ℝ)*(T:ℝ))) := by
    exact_mod_cast hmass
  have hmR : (x:ℝ) ≤ 8*((k:ℝ)+1)*((J:ℝ)*(T:ℝ)) := by nlinarith [hmR0]
  have hkR : (k:ℝ)+1 ≤ B*Real.rpow (x:ℝ) d := by
    have hh : (Nat.log 2 x : ℝ) + 2 ≤ B*Real.rpow (x:ℝ) d :=
      hlog x hx1
    calc
      (k:ℝ)+1 = (Nat.log 2 x : ℝ)+2 := by
        dsimp [k]
        push_cast <;> ring
      _ ≤ _ := hh
  have hjt0 : (0:ℝ) ≤ (J:ℝ)*(T:ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hkR (show (0:ℝ) ≤ 8*((J:ℝ)*(T:ℝ)) by positivity)
  have hareaR : (x:ℝ) ≤ 8*B*Real.rpow (x:ℝ) d*((J:ℝ)*(T:ℝ)) := by nlinarith [hmR,hmul]
  have hdpos := Real.rpow_pos_of_pos hxpos d
  have hpow1 : Real.rpow (x:ℝ) (1-d)*Real.rpow (x:ℝ) d = (x:ℝ) := by
    calc
      _ = Real.rpow (x:ℝ) ((1-d)+d) := (Real.rpow_add hxpos _ _).symm
      _ = Real.rpow (x:ℝ) 1 := congrArg (Real.rpow (x:ℝ)) (by ring)
      _ = _ := Real.rpow_one _
  have hareal : Real.rpow (x:ℝ) (1-d) ≤ 8*B*((J:ℝ)*(T:ℝ)) := by
    have hle : Real.rpow (x:ℝ) (1-d)*Real.rpow (x:ℝ) d ≤
        (8*B*((J:ℝ)*(T:ℝ)))*Real.rpow (x:ℝ) d := by
      calc
        _ = (x:ℝ) := hpow1
        _ ≤ 8*B*Real.rpow (x:ℝ) d*((J:ℝ)*(T:ℝ)) := hareaR
        _ = _ := by ring
    by_contra! hbad
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_right hbad hdpos)
  have hAmax : A ≤ max 1 A := le_max_right _ _
  have h1max : (1:ℝ) ≤ max 1 A := le_max_left _ _
  have hden : 0 < 8*B*max 1 A := mul_pos (mul_pos (by norm_num) hB) hmaxpos
  have hCeq : c*(8*B*max 1 A)=1 := by dsimp [c]; field_simp [ne_of_gt hden]
  have hareaC : c*Real.rpow (x:ℝ) (1-d) ≤ (J:ℝ)*(T:ℝ) := by
    have hbig := mul_le_mul_of_nonneg_right h1max (show (0:ℝ) ≤ 8*B*((J:ℝ)*(T:ℝ)) by positivity)
    have hh : Real.rpow (x:ℝ) (1-d) ≤ (8*B*max 1 A)*((J:ℝ)*(T:ℝ)) := by nlinarith
    have hh' := mul_le_mul_of_nonneg_left hh hc.le
    calc
      _ ≤ c*((8*B*max 1 A)*((J:ℝ)*(T:ℝ))) := hh'
      _ = _ := by calc
        _ = (c*(8*B*max 1 A))*((J:ℝ)*(T:ℝ)) := by ring
        _ = _ := by rw [hCeq,one_mul]
  have hpow2 : Real.rpow (x:ℝ) (1/(p+1)-d)*Real.rpow (x:ℝ) t = Real.rpow (x:ℝ) (1-d) := by
    calc
      _ = Real.rpow (x:ℝ) (1/(p+1)-d+t) := (Real.rpow_add hxpos _ _).symm
      _ = _ := congrArg (Real.rpow (x:ℝ)) (by linarith [htform])
  have hJT := mul_le_mul_of_nonneg_left hTR (show (0:ℝ) ≤ (J:ℝ) by positivity)
  have hhJ : Real.rpow (x:ℝ) (1-d) ≤ (8*B*max 1 A)*((J:ℝ)*Real.rpow (x:ℝ) t) := by
    have h1 := mul_le_mul_of_nonneg_left hJT (show (0:ℝ) ≤ 8*B by positivity)
    have h2 := mul_le_mul_of_nonneg_right hAmax
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hB.le)
        (Nat.cast_nonneg J)) htPow0)
    calc
      _ ≤ 8*B*((J:ℝ)*(T:ℝ)) := hareal
      _ ≤ 8*B*((J:ℝ)*(A*Real.rpow (x:ℝ) t)) := h1
      _ ≤ _ := by nlinarith [h2]
  have hJreal : c*Real.rpow (x:ℝ) (1/(p+1)-d) ≤ (J:ℝ) := by
    have hle : (c*Real.rpow (x:ℝ) (1/(p+1)-d))*Real.rpow (x:ℝ) t ≤
        (J:ℝ)*Real.rpow (x:ℝ) t := by
      calc
        _ = c*Real.rpow (x:ℝ) (1-d) := by rw [mul_assoc,hpow2]
        _ ≤ c*((8*B*max 1 A)*((J:ℝ)*Real.rpow (x:ℝ) t)) := mul_le_mul_of_nonneg_left hhJ hc.le
        _ = _ := by calc
          _ = (c*(8*B*max 1 A))*((J:ℝ)*Real.rpow (x:ℝ) t) := by ring
          _ = _ := by rw [hCeq,one_mul]
    by_contra! hbad
    exact (not_lt_of_ge hle)
      (mul_lt_mul_of_pos_right hbad (Real.rpow_pos_of_pos hxpos t))
  exact ⟨L,J,T,hT,heT.le,hhigh,hend,hareaC,hJreal⟩

#print axioms finite_scale_budget
#print axioms eventual_const_le_power
#print axioms eventual_const_mul_power_le
#print axioms dyadic_log_power
#print axioms window_power_from_local

/-! ## Part XIV. Choice of small-prefix exponent and final scale theorem. -/
lemma choose_scale_exponents (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (hstep : elementaryStep p < q) :
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧
      b*(p+2) < 1-d ∧ b < 1/(p+1)-d ∧
      b*(p+1) < 1 ∧ 1/q < b+1/(p+1)-d := by
  let r : ℝ := 1/(p+2)
  let t : ℝ := 1/(p+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r < t := by
    dsimp [r,t]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hsum : 1/q < t+r := (elementary_step_iff p q (by linarith) (by linarith)).1 hstep
  let d : ℝ := min (r/2) ((t+r-1/q)/4)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hd1 : d ≤ r/2 := min_le_left _ _
  have hd2 : d ≤ (t+r-1/q)/4 := min_le_right _ _
  let b : ℝ := r-d
  have hb : 0 < b := by dsimp [b]; linarith
  have he : r*(p+2)=1 := by
    dsimp [r]
    field_simp [show p+2 ≠ 0 by linarith]
  have h1 : b*(p+2)<1-d := by
    dsimp [b]
    nlinarith [mul_pos hd (show 0 < p+1 by linarith)]
  have h2 : b < t-d := by dsimp [b]; linarith
  have h3 : b*(p+1)<1 := by nlinarith [h1,hb,hd]
  have h4 : 1/q < b+t-d := by dsimp [b]; linarith
  exact ⟨b,d,hb,hd,h1,h2,h3,h4⟩

/-- Select an integer with (M+1) within a factor 2 of a desired scale. -/
lemma small_prefix_floor {z : ℝ} (hz : 2 ≤ z) :
    ∃ M : ℕ, z/2 ≤ (M:ℝ)+1 ∧ (M:ℝ)+1 ≤ z := by
  have hz0 : 0 ≤ z := by linarith
  let m := Nat.floor z
  have hm : (m:ℝ) ≤ z := Nat.floor_le hz0
  have hlt : z < (m:ℝ)+1 := Nat.lt_floor_add_one z
  have hmpos : 0 < m := by
    by_contra hn
    have he : m = 0 := by omega
    rw [he,Nat.cast_zero] at hlt
    linarith
  let M := m-1
  have hM : M+1=m := by dsimp [M]; omega
  have hMR : (M:ℝ)+1=(m:ℝ) := by exact_mod_cast hM
  exact ⟨M,by linarith,by linarith⟩

/-- The elementary scale-selection obligation is a consequence of the
quantitative window, the small-prefix growth bound, and exponent slack. -/
theorem scale_selection_from_window (h : Greedy a S)
    (hwin : WindowPower a S) : ScaleSelection a S := by
  intro p q hp hq hP hstep
  obtain ⟨b,d,hb,hd,hbarea,hbsize,hbprefix,hgain⟩ := choose_scale_exponents p q hp hq hstep
  obtain ⟨C,hC,hprefix⟩ := prefix_upper_from_local h (by linarith) hP
  obtain ⟨c,hc,W,hW⟩ := hwin p d hp hd hP
  obtain ⟨X0,hX0⟩ := eventual_const_le_power (show (0:ℝ) ≤ 2 by norm_num) hb
  obtain ⟨X1,hX1⟩ := eventual_const_mul_power_le
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC.le) hc.le) hbarea
  obtain ⟨X2,hX2⟩ := eventual_const_mul_power_le
    (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hc.le) hbsize
  obtain ⟨X3,hX3⟩ := eventual_const_mul_power_le
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC.le) hbprefix
  refine ⟨c/2,div_pos hc (by norm_num),max W (max X0 (max X1 (max X2 X3))),?_⟩
  intro x hx hx1
  have hWle : W ≤ x := (le_max_left _ _).trans hx
  have hrest := (le_max_right W _).trans hx
  have h0le : X0 ≤ x := (le_max_left _ _).trans hrest
  have hrest1 := (le_max_right X0 _).trans hrest
  have h1le : X1 ≤ x := (le_max_left _ _).trans hrest1
  have hrest2 := (le_max_right X1 _).trans hrest1
  have h2le : X2 ≤ x := (le_max_left _ _).trans hrest2
  have h3le : X3 ≤ x := (le_max_right _ _).trans hrest2
  obtain ⟨L,J,T,hT0,hT,hhigh,hend,harea,hsize⟩ := hW x hWle hx1
  obtain ⟨M,hMlo,hMhi⟩ := small_prefix_floor (hX0 x h0le)
  have hxR : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx1
  have hxpos : (0:ℝ) < (x:ℝ) := by linarith
  have hMpos : (0:ℝ) ≤ (M:ℝ)+1 := add_nonneg (Nat.cast_nonneg M) zero_le_one
  have hbPow0 : 0 ≤ Real.rpow (x:ℝ) b := Real.rpow_nonneg hxpos.le _
  have hSp : (S M:ℝ) ≤ C*Real.rpow (x:ℝ) (b*(p+1)) := by
    calc
      _ ≤ C*Real.rpow ((M:ℝ)+1) (p+1) := hprefix M
      _ ≤ C*Real.rpow (Real.rpow (x:ℝ) b) (p+1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hMpos hMhi (by linarith)) hC.le
      _ = _ := congrArg (fun z : ℝ => C*z) (Real.rpow_mul hxpos.le _ _).symm
  have hareaP := hX1 x h1le hx1
  have hareaP' : (4*C)*Real.rpow (x:ℝ) (b*(p+2)) ≤ c*Real.rpow (x:ℝ) (1-d) := by
    have hh := mul_le_mul_of_nonneg_left hareaP hc.le
    calc
      _ = c*((4*C/c)*Real.rpow (x:ℝ) (b*(p+2))) := by field_simp [ne_of_gt hc]
      _ ≤ _ := hh
  have hprod : Real.rpow (x:ℝ) b * Real.rpow (x:ℝ) (b*(p+1)) =
      Real.rpow (x:ℝ) (b*(p+2)) := by
    calc
      _ = Real.rpow (x:ℝ) (b+b*(p+1)) := (Real.rpow_add hxpos _ _).symm
      _ = _ := congrArg (Real.rpow (x:ℝ)) (by ring)
  have hSp0 : (0:ℝ) ≤ (S M:ℝ) := Nat.cast_nonneg _
  have hareaReal : 4*((M:ℝ)+1)*(S M:ℝ) ≤ (J:ℝ)*(T:ℝ) := by
    calc
      _ ≤ 4*Real.rpow (x:ℝ) b*(S M:ℝ) := by
        have hh := mul_le_mul_of_nonneg_right hMhi hSp0
        linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4 by norm_num)]
      _ ≤ 4*Real.rpow (x:ℝ) b*(C*Real.rpow (x:ℝ) (b*(p+1))) :=
        mul_le_mul_of_nonneg_left hSp (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hbPow0)
      _ = (4*C)*Real.rpow (x:ℝ) (b*(p+2)) := by
        calc
          _ = (4*C)*(Real.rpow (x:ℝ) b*Real.rpow (x:ℝ) (b*(p+1))) := by ring
          _ = _ := by rw [hprod]
      _ ≤ _ := hareaP'.trans harea
  have hsizeP := hX2 x h2le hx1
  have hsizeReal : 4*((M:ℝ)+1) ≤ (J:ℝ) := by
    calc
      _ ≤ 4*Real.rpow (x:ℝ) b := mul_le_mul_of_nonneg_left hMhi (by norm_num)
      _ = c*((4/c)*Real.rpow (x:ℝ) b) := by field_simp [ne_of_gt hc]
      _ ≤ c*Real.rpow (x:ℝ) (1/(p+1)-d) := mul_le_mul_of_nonneg_left hsizeP hc.le
      _ ≤ _ := hsize
  have hsmallP : 4*C*Real.rpow (x:ℝ) (b*(p+1)) ≤ (x:ℝ) := by
    calc
      _ ≤ Real.rpow (x:ℝ) 1 := hX3 x h3le hx1
      _ = _ := Real.rpow_one _
  have hsmallReal : 4*(S M:ℝ) ≤ (x:ℝ) := by linarith
  have hareaN : 4*(M+1)*S M ≤ J*T := by exact_mod_cast hareaReal
  have hsizeN : 4*(M+1) ≤ J := by exact_mod_cast hsizeReal
  have hsmallN : 4*S M ≤ x := by exact_mod_cast hsmallReal
  obtain ⟨hML,hhi,hlo,hbudget⟩ := finite_scale_budget h
    (show 0 < x by omega) hT hT0 hhigh hend hsmallN hareaN hsizeN
  have hpow : Real.rpow (x:ℝ) (1/(p+1)-d)*Real.rpow (x:ℝ) b =
      Real.rpow (x:ℝ) (b+1/(p+1)-d) := by
    calc
      _ = Real.rpow (x:ℝ) (1/(p+1)-d+b) := (Real.rpow_add hxpos _ _).symm
      _ = _ := congrArg (Real.rpow (x:ℝ)) (by ring)
  have hlarge : c/2*Real.rpow (x:ℝ) (1/q) ≤ (J:ℝ)*((M:ℝ)+1) := by
    calc
      _ ≤ c/2*Real.rpow (x:ℝ) (b+1/(p+1)-d) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hxR hgain.le)
          (div_nonneg hc.le (by norm_num))
      _ = (c*Real.rpow (x:ℝ) (1/(p+1)-d))*(Real.rpow (x:ℝ) b/2) := by
        rw [← hpow]
        ring
      _ ≤ (J:ℝ)*((M:ℝ)+1) :=
        mul_le_mul hsize hMlo (div_nonneg hbPow0 (by norm_num)) (Nat.cast_nonneg _)
  refine ⟨L,J,M,T,hML,hT,hT0,hhi,hlo,hbudget,?_⟩
  exact_mod_cast hlarge

/-- This statement no longer assumes ScaleSelection. -/
theorem scale_selection (h : Greedy a S) : ScaleSelection a S :=
  scale_selection_from_window h (window_power_from_local h)

/-- Main elementary bound: only the external published starter remains.
The user must compile and audit this declaration before claiming verification. -/
theorem elementary_from_published (h : Greedy a S)
    (hpub : GlobalPower a (17/10)) : ElementaryTarget a :=
  elementary_from_published_and_scales h hpub (scale_selection h)

#print axioms choose_scale_exponents
#print axioms small_prefix_floor
#print axioms scale_selection_from_window
#print axioms scale_selection
#print axioms elementary_from_published
#check elementary_from_published
#print GlobalPower
#print ElementaryTarget

end Hofstadter423

#eval "HOFSTADTER V9 WINDOW REPAIR - END"
