import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open Finset
namespace Hof423
set_option maxHeartbeats 800000

variable {ι : Type*}

-- Three-factor interpolation for a weighted count of wedges.
theorem wedgeHolder (s : Finset ι) (c r : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i) :
    (∑ i ∈ s, c i * r i)^3 ≤
    (∑ i ∈ s, c i ^ 2) * (∑ i ∈ s, r i) * (∑ i ∈ s, c i * r i ^ 2) := by
  let u := fun i => c i * Real.sqrt (r i)
  let v := fun i => u i * r i
  have hu : ∀ i, u i ^ 2 = c i ^ 2 * r i := by
    intro i
    simp [u, mul_pow, Real.sq_sqrt (hr i)]
  have hv : ∀ i, v i ^ 2 = c i * r i * (c i * r i ^ 2) := by
    intro i
    rw [show v i = u i * r i from rfl, mul_pow, hu]
    ring
  have h₁ := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i _ => sq_nonneg (c i)) (fun i _ => hr i) (fun i _ => hu i)
  have h₂ := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i _ => mul_nonneg (hc i) (hr i))
    (fun i _ => mul_nonneg (hc i) (sq_nonneg (r i))) (fun i _ => hv i)
  have h₃ := sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (fun i _ => show 0 ≤ u i from mul_nonneg (hc i) (Real.sqrt_nonneg _))
    (fun i _ => show 0 ≤ v i from mul_nonneg
      (mul_nonneg (hc i) (Real.sqrt_nonneg _)) (hr i))
    (r := fun i => c i * r i) (by
      intro i _
      rw [show v i = u i * r i from rfl, ← mul_assoc, ← sq, hu, mul_pow]
      ring)
  have hn := sum_nonneg (s := s) (fun i _ => mul_nonneg (hc i) (hr i))
  rcases hn.eq_or_lt with he|hp
  · rw [← he, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun i _ => hr i))
      (sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  have h := pow_le_pow_left₀ (sq_nonneg _) h₃ 2
  rw [mul_pow] at h
  exact le_trans (by ring_nf; exact le_refl _) (le_trans h
    ((mul_le_mul h₁ h₂ (sq_nonneg _) (le_trans (sq_nonneg _) h₁)).trans (by ring_nf; exact le_refl _)))

-- The Gram lower bound, with one column per translate of the low set.
variable {κ : Type*}
theorem gramLower (s : Finset ι) (k : Finset κ)
    (p : ι → κ → ℝ) (q : κ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hq : ∀ z, 0 ≤ q z)
    (cover : ∀ z ∈ k, d * q z ≤ ∑ i ∈ s, p i z) :
    d^2 * (∑ z ∈ k, q z ^ 2) ≤
    (s.card : ℝ) * ∑ z ∈ k, ∑ i ∈ s, p i z ^ 2 := by
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro z hz
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hd (hq z)) (cover z hz) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => p i z)

-- Upper estimate on a collection of difference pairs.
theorem wedgeUpper (s : Finset ι) (c r : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    {T U d δ : ℝ} (hT : 0 ≤ T)
    (fibres : ∑ i ∈ s, c i ^ 2 ≤ T)
    (triples : δ^2 * (∑ i ∈ s, r i) ≤ U)
    (cap : ∑ i ∈ s, c i * r i ^ 2 ≤ d * T) :
    (∑ i ∈ s, c i * r i)^3 * δ^2 ≤ T^2 * U * d := by
  have hn := sum_nonneg (s := s) (fun i _ => hr i)
  have hu := le_trans (mul_nonneg (sq_nonneg _) hn) triples
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (wedgeHolder s c r hc hr) (sq_nonneg δ)
    _ = (∑ i ∈ s, c i ^ 2) * (δ^2 * ∑ i ∈ s, r i) *
          (∑ i ∈ s, c i * r i ^ 2) := by ring
    _ ≤ T * U * (d*T) := by
      exact mul_le_mul (mul_le_mul fibres triples (by positivity) hT) cap
        (sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

-- Elimination in the incidence estimate. M is the restricted mass, J the
-- number of allowed shifts, m the number of vertices.
theorem eliminate {M m J d δ X T U : ℝ}
    (hm : 0 < m) (hj : 0 < J) (hM : 0 < M)
    (hd : 8*m*d = M) (hδ : 2*J*δ = M)
    (lower : d^2 * (δ * M / 4) ≤ m * X)
    (upper : X^3 * δ^2 ≤ T^2 * U * d) :
    M^13 ≤ 2^26 * m^8 * J^5 * T^2 * U := by
  have dp : 0 < d := pos_of_mul_pos_right (hd.symm ▸ hM : 0 < 8*m*d) (by positivity)
  have de : 0 < δ := pos_of_mul_pos_right (hδ.symm ▸ hM : 0 < 2*J*δ) (by positivity)
  have h := pow_le_pow_left₀ (by positivity) lower 3
  apply le_of_mul_le_mul_right _ dp
  calc
    _ = (2^26 * m^5 * J^5) * ((d^2 * (δ*M/4))^3 * δ^2) := by
      calc
        _ = M^5 * M^5 * M^3 * d := by ring
        _ = (8*m*d)^5 * (2*J*δ)^5 * M^3 * d := by rw [hd,hδ]
        _ = _ := by ring
    _ ≤ (2^26 * m^5 * J^5) * ((m*X)^3 * δ^2) := by gcongr
    _ = (2^26 * m^8 * J^5) * (X^3 * δ^2) := by ring
    _ ≤ (2^26 * m^8 * J^5) * (T^2 * U * d) := by gcongr
    _ = _ := by ring

-- Uniform version, no eigenvector and no regularity assumption.
variable {τ : Type*}
theorem restricted (s : Finset ι) (k : Finset κ) (b : Finset τ)
    (p : ι → κ → ℝ) (q : κ → ℝ) (c r : τ → ℝ)
    {M J T U : ℝ} (hm : 0 < (s.card : ℝ)) (hj : 0 < J) (hM : 0 < M)
    (hT : 0 ≤ T) (hq : ∀ z, 0 ≤ q z)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (cover : ∀ z ∈ k, M / (8 * s.card) * q z ≤ ∑ i ∈ s, p i z)
    (mass : M / (2*J) * M / 4 ≤ ∑ z ∈ k, q z ^ 2)
    (regroup : (∑ z ∈ k, ∑ i ∈ s, p i z ^ 2) = ∑ i ∈ b, c i * r i)
    (fibres : ∑ i ∈ b, c i ^ 2 ≤ T)
    (triples : (M / (2*J))^2 * (∑ i ∈ b, r i) ≤ U)
    (cap : ∑ i ∈ b, c i * r i ^ 2 ≤ M / (8 * s.card) * T) :
    M^13 ≤ 2^26 * (s.card : ℝ)^8 * J^5 * T^2 * U := by
  have l := gramLower s k p q _ (by positivity : 0 ≤ M / (8 * s.card)) hq cover
  rw [regroup] at l
  exact eliminate (d := M/(8*s.card)) (δ := M/(2*J)) hm hj hM
    (by field_simp) (by field_simp)
    ((mul_le_mul_of_nonneg_left mass (sq_nonneg _)).trans l)
    (wedgeUpper b c r hc hr hT fibres triples cap)

-- Each lag has its own set of at most J distinct high differences.
theorem lagTotal (s : Finset ι) (mass : ι → ℝ) {m J T U L : ℝ}
    (hL : 0 ≤ L)
    (bound : L^13 = 2^26 * m^8 * J^5 * T^2 * U)
    (lag : ∀ i ∈ s, mass i ^ 13 ≤ 2^26 * m^8 * J^5 * T^2 * U) :
    ∑ i ∈ s, mass i ≤ s.card * L := by
  have h : ∀ i ∈ s, mass i ≤ L := by
    intro i hi
    by_contra! hn
    exact (not_lt_of_ge (lag i hi)) (bound ▸ pow_lt_pow_left₀ hn hL (by decide : 13 ≠ 0))
  simpa using sum_le_sum h

theorem crossCount (s : Finset ι) (f : ι → ℝ) {J m : ℝ}
    (total : ∑ i ∈ s, f i = J*m)
    (collision : ∑ i ∈ s, f i ^ 2 ≤ 3 * (J*m)) (h : 0 < J*m) :
    J*m ≤ 3 * (s.card : ℝ) := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, total] at cs
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (J*m)^2 := by ring
    _ ≤ _ := cs
    _ ≤ (s.card : ℝ) * (3 * (J*m)) := by gcongr
    _ = _ := by ring

-- Fixed-lag monotonicity over a convex prefix.
theorem lagStrict (S : ℕ → ℤ)
    (hg : StrictMono (fun i => S (i+1) - S i)) (k : ℕ) (hk : 0 < k) :
    StrictMono (fun i => S (i+k) - S i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := hg (show i < i+k by omega)
  dsimp at *
  rw [show i+1+k = i+k+1 by omega]
  omega
end Hof423


namespace Hof423
variable (A : Finset ℤ)
abbrev Six := A × A × A × A × A × A
def sameWedge (z : Six A) : Prop :=
  let (a,b,i,u,v,j) := z
  (a:ℤ)-i = (u:ℤ)-j ∧ (b:ℤ)-i = (v:ℤ)-j

def sameTranslation (z : Six A) : Prop :=
  let (a,b,i,u,v,j) := z
  (a:ℤ)-u = (i:ℤ)-j ∧ (b:ℤ)-v = (i:ℤ)-j

theorem squareFibres :
    {z : Six A | sameWedge A z} = {z : Six A | sameTranslation A z} := by
  ext ⟨a,b,i,u,v,j⟩
  simp only [Set.mem_setOf_eq, sameWedge, sameTranslation]
  omega

-- Here s=a-u, t=b-v and s-t=i-j.
def tripleDiff (z : Six A) : Prop :=
  let (a,b,i,u,v,j) := z
  ((a:ℤ)-u) - ((b:ℤ)-v) = (i:ℤ)-j

def threeSum (z : Six A) : Prop :=
  let (a,b,i,u,v,j) := z
  (a:ℤ)+b+i = (u:ℤ)+v+j

def momentEquiv : {z : Six A // tripleDiff A z} ≃ {z : Six A // threeSum A z} where
  toFun := by
    rintro ⟨⟨a,b,i,u,v,j⟩, h⟩
    exact ⟨(a,v,j,u,b,i), by simp only [threeSum]; simp only [tripleDiff] at h; omega⟩
  invFun := by
    rintro ⟨⟨a,b,i,u,v,j⟩, h⟩
    exact ⟨(a,v,j,u,b,i), by simp only [tripleDiff]; simp only [threeSum] at h; omega⟩
  left_inv := by rintro ⟨⟨a,b,i,u,v,j⟩,h⟩; rfl
  right_inv := by rintro ⟨⟨a,b,i,u,v,j⟩,h⟩; rfl

def Fibre (u : ℤ) := {z : A × A // (z.1:ℤ) - z.2 = u}
def Shared (x y : ℤ) := {z : A × A // x - (z.1:ℤ) = y - (z.2:ℤ)}

def gramEquiv (x y : ℤ) : Shared A x y ≃ Fibre A (x-y) where
  toFun := fun ⟨z,h⟩ => ⟨z, by omega⟩
  invFun := fun ⟨z,h⟩ => ⟨z, by omega⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem crossEq (y z a b : ℤ) : y-a = z-b ↔ y-z = a-b := by omega

#print axioms squareFibres
#print axioms momentEquiv
#print axioms gramEquiv
end Hof423

open Finset Real
namespace Hof423
set_option maxHeartbeats 1200000

-- Vertices have natural indices. Shifts are signed.
structure Lag (s : Finset ℕ) (J T U M : ℝ) where
  k : Finset ℤ
  b : Finset (ℤ × ℤ)
  p : ℕ → ℤ → ℝ
  q : ℤ → ℝ
  c : ℤ × ℤ → ℝ
  r : ℤ × ℤ → ℝ
  hq : ∀ z, 0 ≤ q z
  hc : ∀ i, 0 ≤ c i
  hr : ∀ i, 0 ≤ r i
  cover : ∀ z ∈ k, M / (8 * s.card) * q z ≤ ∑ i ∈ s, p i z
  mass : M / (2*J) * M / 4 ≤ ∑ z ∈ k, q z ^ 2
  regroup : (∑ z ∈ k, ∑ i ∈ s, p i z ^ 2) = ∑ i ∈ b, c i * r i
  fibres : ∑ i ∈ b, c i ^ 2 ≤ T
  triples : (M / (2*J))^2 * (∑ i ∈ b, r i) ≤ U
  cap : ∑ i ∈ b, c i * r i ^ 2 ≤ M / (8 * s.card) * T

theorem budget {K m J T U p t E : ℝ}
    (hk : 0 < K) (hm : 0 < m) (hj : 0 < J) (ht : 0 < T) (hu : 0 < U)
    (lagSize : log K ≤ (p+1)*log m - t + E)
    (moments : 26 * log 2 + 2 * log T + log U ≤ 10 * log m + E)
    (scale : (13*p+18)*log m ≤ 13*t + 8*log J - 14*E) :
    2^26 * m^8 * J^5 * T^2 * U ≤ (J*m/K)^13 := by
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_div (by positivity) hk.ne']
  simp only [log_mul (by positivity : (2:ℝ)^26 * m^8 * J^5 * T^2 ≠ 0) hu.ne',
    log_mul (by positivity : (2:ℝ)^26 * m^8 * J^5 ≠ 0) (pow_ne_zero 2 ht.ne'),
    log_mul (by positivity : (2:ℝ)^26 * m^8 ≠ 0) (pow_ne_zero 5 hj.ne'),
    log_mul (by norm_num : (2:ℝ)^26 ≠ 0) (pow_ne_zero 8 hm.ne'),
    log_mul hj.ne' hm.ne', log_pow]
  push_cast
  linarith

structure Band (D : ℕ → ℕ) (x : ℕ) (p η : ℝ) where
  s : Finset ℕ
  lags : Finset ℕ
  values : Finset ℕ
  freq : ℕ → ℝ
  mass : ℕ → ℝ
  J : ℝ
  T : ℝ
  U : ℝ
  t : ℝ
  hm : 0 < (s.card : ℝ)
  hj : 0 < J
  ht : 0 < T
  hu : 0 < U
  bandSize : (1-η)*log x ≤ (p+1)*log J
  length : (1-η)*log x ≤ t + log J
  rounding : 13*t + 8*log J - 15*η*log x ≤ (13*p+18)*log s.card
  scale : (13*p+18)*log s.card ≤ 13*t + 8*log J - 14*(η*log x)
  lagSize : 0 < (lags.card : ℝ) →
    log lags.card ≤ (p+1)*log s.card - t + η*log x
  moments : 26 * log 2 + 2 * log T + log U ≤ 10 * log s.card + η*log x
  witness : ∀ i ∈ lags, 0 < mass i → Lag s J T U (mass i)
  support : values.card ≤ D x
  total : ∑ i ∈ values, freq i = J*s.card
  split : ∑ i ∈ values, freq i ^ 2 ≤ J*s.card + 2 * ∑ i ∈ lags, mass i

variable {D : ℕ → ℕ} {x : ℕ} {p η : ℝ}
theorem Band.count (B : Band D x p η) :
    B.J*B.s.card ≤ 3*(D x : ℝ) := by
  have hm := B.hm
  have hj := B.hj
  have h : ∑ i ∈ B.lags, B.mass i ≤ B.J*B.s.card := by
    rcases B.lags.eq_empty_or_nonempty with he|hn
    · rw [he, sum_empty]; positivity
    have hk : 0 < (B.lags.card : ℝ) := by exact_mod_cast card_pos.mpr hn
    have bu := budget hk hm hj B.ht B.hu (B.lagSize hk) B.moments B.scale
    have h1 : ∀ i ∈ B.lags, B.mass i ≤ B.J*B.s.card/B.lags.card := by
      intro i hi
      by_contra! hgt
      have hp := lt_trans (by positivity) hgt
      let w := B.witness i hi hp
      have h2 := restricted B.s w.k w.b w.p w.q w.c w.r hm hj hp B.ht.le
        w.hq w.hc w.hr w.cover w.mass w.regroup w.fibres w.triples w.cap
      exact (not_lt_of_ge (h2.trans bu)) (pow_lt_pow_left₀ hgt (by positivity) (by decide))
    calc
      _ ≤ _ := sum_le_sum h1
      _ = _ := by rw [sum_const, nsmul_eq_mul]; field_simp
  have ha := crossCount B.values B.freq B.total (by linarith [B.split]) (mul_pos hj hm)
  exact ha.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast B.support) (by norm_num))

theorem Band.step (B : Band D x p η)
    (hx : 0 ≤ log x) (small : log 3 ≤ η * log x)
    (hp : 18/13 + 1000*η ≤ p) (pu : p ≤ 13)
    (he : 0 < η) :
    log x ≤ (p-η)*log (D x) := by
  have hm := B.hm
  have hj := B.hj
  have hD : 0 < (D x : ℝ) := by nlinarith [B.count, mul_pos hj hm]
  have hlog := (log_le_log_iff (by positivity) (by positivity)).mpr B.count
  rw [log_mul hj.ne' hm.ne', log_mul (by norm_num) hD.ne'] at hlog
  have hp' : 0 < p-η := by linarith
  have hb : 0 < 13*p+18 := by linarith
  have hlow : (26-228*η)*log x ≤ (13*p+18)*log (D x) := by
    have r := mul_le_mul_of_nonneg_left hlog hb.le
    have a := mul_le_mul_of_nonneg_left small hb.le
    have z := mul_le_mul_of_nonneg_right pu (mul_nonneg he.le hx)
    linarith only [r, a, z, B.bandSize, B.rounding, B.length]
  have hc : 13*p + 18 ≤ (p-η)*(26-228*η) := by
    nlinarith [mul_le_mul_of_nonneg_right pu he.le]
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_right hc hx, mul_le_mul_of_nonneg_left hlow hp'.le]

def Good (D : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ N : ℕ, ∀ x : ℕ, N ≤ x → log x ≤ p * log (D x)

def Scales (D : ℕ → ℕ) : Prop :=
  ∀ p η : ℝ, 0 < η → 18/13 + 1000*η ≤ p → p ≤ 13 → Good D p →
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      0 ≤ log x ∧ log 3 ≤ η * log x ∧ Nonempty (Band D x p η)

theorem iterate (starter : Good D 13) (build : Scales D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ p : ℝ, p ≤ 18/13 + ε ∧ 0 < p ∧ Good D p := by
  let η := ε/1000
  have he' : 0 < η := by positivity
  by_contra hn
  have recu : ∀ n : ℕ, Good D (13 - n*η) ∧ 0 < 13 - (n:ℝ)*η := by
    intro n
    induction n with
    | zero => simpa using And.intro starter (by norm_num : (0 : ℝ) < 13)
    | succ n ih =>
      have hp : 18/13 + ε < 13 - (n:ℝ)*η :=
        lt_of_not_ge fun h => hn ⟨_,h,ih.2,ih.1⟩
      have hl : 18/13 + 1000*η ≤ 13 - (n:ℝ)*η := by unfold η at *; linarith
      have hu : 13 - (n:ℝ)*η ≤ 13 := sub_le_self _ (by positivity)
      obtain ⟨N,hN⟩ := build _ _ he' hl hu ih.1
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      refine ⟨⟨N, ?_⟩, by linarith⟩
      intro x hx
      obtain ⟨hlog, hsmall, ⟨B⟩⟩ := hN x hx
      exact B.step hlog hsmall hl hu he'
  obtain ⟨n,hn'⟩ := exists_nat_gt (13/η)
  linarith [(div_lt_iff₀ he').mp hn', (recu n).2]

theorem growth (a : ℕ → ℕ) (starter : Good D 13) (build : Scales D)
    (index : ∀ n, n ≤ a n) (localCount : ∀ n, D (a n) ≤ n)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) ≤ (n : ℝ) ^ ((18:ℝ)/13 + ε) := by
  obtain ⟨p,hp,hpos,N,hN⟩ := iterate starter build he
  refine ⟨max 2 N, ?_⟩
  intro n hn
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have na : 1 < (a n:ℝ) := nn.trans_le (by exact_mod_cast index n)
  have h := hN (a n) (by have := index n; omega)
  have hd : 0 < (D (a n) : ℝ) := by
    by_contra! hzero
    rw [le_antisymm hzero (by positivity), log_zero, mul_zero] at h
    exact (not_lt_of_ge h) (log_pos na)
  have np : 0 < (n:ℝ) := by linarith
  apply (log_le_log_iff (by linarith : 0 < (a n : ℝ)) (by positivity)).mp
  rw [log_rpow np]
  exact h.trans (mul_le_mul_of_nonneg_left
    (log_le_log hd (by exact_mod_cast localCount n)) hpos.le |>.trans
      (mul_le_mul_of_nonneg_right hp (log_pos nn).le))

#print axioms restricted
#print axioms lagStrict
#print axioms Band.count
#print axioms growth
end Hof423

open Finset
namespace Hof423
set_option maxHeartbeats 900000
variable {α β : Type*}

def deg (s : Finset α) (w : α → α → ℝ) (a : α) := ∑ i ∈ s, w a i

noncomputable def capped (s : Finset α) (w : α → α → ℝ) (d : ℝ) (a i : α) :=
  if d ≤ deg s w a then d / deg s w a * w a i else 0

theorem capRow (s : Finset α) (w : α → α → ℝ) {d : ℝ} (hd : 0 < d) (a : α) :
    deg s (capped s w d) a = if d ≤ deg s w a then d else 0 := by
  conv_lhs => unfold deg
  by_cases h : d ≤ deg s w a
  · have hp := hd.trans_le h
    simp only [capped, if_pos h, ← mul_sum]
    exact div_mul_cancel₀ d hp.ne'
  · simp only [capped, if_neg h, sum_const_zero]

theorem capRange (s : Finset α) (w : α → α → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a i, 0 ≤ w a i) (a i : α) :
    0 ≤ capped s w d a i ∧ capped s w d a i ≤ w a i := by
  unfold capped
  split
  next h =>
    have hn : 0 < deg s w a := hd.trans_le h
    exact ⟨mul_nonneg (div_nonneg hd.le hn.le) (hw a i),
      mul_le_of_le_one_left (hw a i) ((div_le_one hn).mpr h)⟩
  next => exact ⟨le_rfl, hw a i⟩

-- Edges discarded by deleting low-degree vertices on either side.
theorem lost (s : Finset α) (w e : α → α → ℝ) {d : ℝ} (hd : 0 < d)
    (hw : ∀ a i, e a i ≤ w a i) :
    (∑ a ∈ s, ∑ i ∈ s, if d ≤ deg s w a then 0 else e a i) ≤ s.card * d := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a _
  by_cases h : d ≤ deg s w a
  · simp [h, hd.le]
  · simp only [if_neg h]
    exact (sum_le_sum fun i _ => hw a i).trans (le_of_not_ge h)

theorem keep (s : Finset α) (w e R : α → α → ℝ) {d δ M : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (scale : 8 * s.card * d = M)
    (he : ∀ a i, 0 ≤ e a i)
    (hl : ∀ a i, e a i ≤ w a i) (hright : ∀ a i, e i a ≤ w a i)
    (mass : M/2 ≤ ∑ a ∈ s, ∑ i ∈ s, e a i)
    (pop : ∀ a i, δ * e a i ≤ R a i) :
    δ * M / 4 ≤ ∑ a ∈ s, ∑ i ∈ s,
      if d ≤ deg s w a ∧ d ≤ deg s w i then R a i else 0 := by
  have l := lost s w e hd hl
  have r := lost s w (fun a i => e i a) hd hright
  rw [sum_comm] at r
  let drop := fun a i => if d ≤ deg s w a then 0 else e a i
  let back := fun a i => if d ≤ deg s w i then 0 else e a i
  have hp : ∀ a i, δ * (e a i - drop a i - back a i) ≤
      if d ≤ deg s w a ∧ d ≤ deg s w i then R a i else 0 := by
    intro a i
    unfold drop back
    by_cases h : d ≤ deg s w a <;> by_cases k : d ≤ deg s w i <;>
      simp [h,k] <;> nlinarith [he a i, pop a i]
  have ht := sum_le_sum (s := s) fun a _ => sum_le_sum (s := s) fun i _ => hp a i
  simp only [← mul_sum, sum_sub_distrib] at ht
  apply le_trans _ ht
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  unfold drop back
  linarith

-- Grouping the capped rows by the auxiliary Gram coordinate z.
theorem colTotal (s : Finset α) (w : α → α → ℝ) (h : α → β → ℝ)
    {d : ℝ} (hd : 0 < d) (z : β) :
    d * (∑ a ∈ s, if d ≤ deg s w a then h a z else 0) =
      ∑ i ∈ s, ∑ a ∈ s, capped s w d a i * h a z := by
  rw [sum_comm (s := s) (t := s), mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  change _ = deg s (capped s w d) a * h a z
  rw [capRow s w hd]
  split <;> ring

theorem gramExpand (s : Finset α) (k : Finset β) (h : α → β → ℝ) :
    (∑ z ∈ k, (∑ a ∈ s, h a z)^2) =
      ∑ a ∈ s, ∑ b ∈ s, ∑ z ∈ k, h a z * h b z := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem retainedGram (s : Finset α) (k : Finset β) (h : α → β → ℝ)
    (w e R : α → α → ℝ) {d δ M : ℝ}
    (hd : 0 < d) (hδ : 0 < δ) (scale : 8 * s.card * d = M)
    (he : ∀ a i, 0 ≤ e a i)
    (hl : ∀ a i, e a i ≤ w a i) (hright : ∀ a i, e i a ≤ w a i)
    (mass : M/2 ≤ ∑ a ∈ s, ∑ i ∈ s, e a i)
    (pop : ∀ a i, δ * e a i ≤ R a i)
    (kernel : ∀ a i, R a i = ∑ z ∈ k, h a z * h i z) :
    δ*M/4 ≤ ∑ z ∈ k, (∑ a ∈ s, if d ≤ deg s w a then h a z else 0)^2 := by
  rw [gramExpand s k (fun a z => if d ≤ deg s w a then h a z else 0)]
  apply (keep s w e R hd hδ scale he hl hright mass pop).trans
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro i _
  by_cases ha : d ≤ deg s w a <;> by_cases hi : d ≤ deg s w i <;>
    simp [ha, hi, kernel]

-- Bounding the square moment of weighted fibres by a translation count.
theorem fibreCap (b : Finset α) (c count : α → ℝ) {T : ℝ}
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i ∈ b, c i ≤ count i)
    (pairs : ∑ i ∈ b, count i ^ 2 ≤ T) :
    ∑ i ∈ b, c i ^ 2 ≤ T := by
  exact le_trans (sum_le_sum fun i hi => pow_le_pow_left₀ (hc i) (h i hi) 2) pairs
end Hof423

namespace Hof423
set_option maxHeartbeats 900000
-- The edge functions can be extended by zero off s. The following
-- constructor isolates the difference-fibre identities still to be supplied.
noncomputable def fromGraph (s : Finset ℕ) (k : Finset ℤ) (b : Finset (ℤ × ℤ))
    (w e R : ℕ → ℕ → ℝ) (h : ℕ → ℤ → ℝ) (c r count : ℤ × ℤ → ℝ)
    {M J T U : ℝ} (hm : 0 < (s.card : ℝ)) (hj : 0 < J) (hM : 0 < M)
    (he : ∀ a i, 0 ≤ e a i) (hh : ∀ a z, 0 ≤ h a z)
    (hl : ∀ a i, e a i ≤ w a i) (hright : ∀ a i, e i a ≤ w a i)
    (mass : M/2 ≤ ∑ a ∈ s, ∑ i ∈ s, e a i)
    (pop : ∀ a i, M/(2*J) * e a i ≤ R a i)
    (kernel : ∀ a i, R a i = ∑ z ∈ k, h a z * h i z)
    (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (dom : ∀ i ∈ b, c i ≤ count i)
    (pairs : ∑ i ∈ b, count i ^ 2 ≤ T)
    (regroup : (∑ z ∈ k, ∑ i ∈ s,
      (∑ a ∈ s, capped s w (M/(8*s.card)) a i * h a z)^2) = ∑ i ∈ b, c i * r i)
    (triples : (M / (2*J))^2 * (∑ i ∈ b, r i) ≤ U)
    (cap : ∑ i ∈ b, c i * r i ^ 2 ≤ M / (8 * s.card) * T) : Lag s J T U M where
  k := k
  b := b
  p := fun i z => ∑ a ∈ s, capped s w (M/(8*s.card)) a i * h a z
  q := fun z => ∑ a ∈ s, if M/(8*s.card) ≤ deg s w a then h a z else 0
  c := c
  r := r
  hq := fun z => sum_nonneg fun a _ => by split <;> [exact hh a z; exact le_rfl]
  hc := hc
  hr := hr
  cover := fun z _ => (colTotal s w h (by positivity : 0 < M/(8*s.card)) z).le
  mass := retainedGram s k h w e R (by positivity : 0 < M/(8*s.card))
    (by positivity : 0 < M/(2*J)) (by field_simp) he hl hright mass pop kernel
  regroup := regroup
  fibres := fibreCap b c count hc dom pairs
  triples := triples
  cap := cap

#print axioms retainedGram
#print axioms fromGraph
end Hof423

open Finset
namespace Hof423

-- One-based indexing, with a dummy zero.
def pref (a : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, a (i+1)
def available (a : ℕ → ℕ) (k b : ℕ) : Prop :=
  a k < b ∧ ∃ i j : ℕ, i+2 ≤ j ∧ j ≤ k ∧ b = pref a j - pref a i

structure Greedy (a : ℕ → ℕ) : Prop where
  zero : a 0 = 0
  one : a 1 = 1
  two : a 2 = 2
  least : ∀ k, 2 ≤ k → IsLeast {b | available a k b} (a (k+1))

variable {a : ℕ → ℕ}

theorem Greedy.inc (g : Greedy a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro i
  match i with
  | 0 => simp [g.zero, g.one]
  | 1 => simp [g.one, g.two]
  | n+2 => exact (g.least _ (by omega)).1.1

theorem Greedy.index (g : Greedy a) (n : ℕ) : n ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (g.inc (Nat.lt_succ_self _)))

theorem pref_step (a : ℕ → ℕ) (i : ℕ) :
    pref a (i+1) = pref a i + a (i+1) := sum_range_succ _ _

theorem Greedy.pref_inc (g : Greedy a) : StrictMono (pref a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [pref_step]
  have := g.index (i+1)
  omega

theorem Greedy.closed (g : Greedy a) {i j : ℕ} (h : i < j) :
    ∃ n, a n = pref a j - pref a i := by
  classical
  cases j with
  | zero => omega
  | succ k =>
    rw [pref_step]
    by_cases eq : i = k
    · subst i; exact ⟨k+1, by omega⟩
    have hp := g.pref_inc (show i < k by omega)
    let b := pref a k + a (k+1) - pref a i
    have hb : a (k+1) < b := by unfold b; omega
    have ex : ∃ n, b ≤ a n := ⟨b, g.index b⟩
    let n := Nat.find ex
    have hn : b ≤ a n := Nat.find_spec ex
    have hl : k+1 < n := g.inc.lt_iff_lt.mp (hb.trans_le hn)
    have hprev : a (n-1) < b := Nat.lt_of_not_ge fun hh =>
      (not_le_of_gt (show n-1 < n by omega)) (Nat.find_min' ex hh)
    have hav : available a (n-1) b :=
      ⟨hprev, i, k+1, by omega, by omega, by rw [pref_step]⟩
    have hu : a (n-1+1) ≤ b := (g.least (n-1) (by omega)).2 hav
    rw [show n-1+1 = n by omega] at hu
    exact ⟨n, le_antisymm hu hn⟩

theorem Greedy.double (g : Greedy a) {n : ℕ} (h : 1 ≤ n) :
    a (n+1) ≤ 2*a n := by
  by_cases hn : n = 1
  · subst n; simp [g.one, g.two]
  have h1 := g.index (n-1)
  have h2 := g.inc (show n-1 < n by omega)
  have hav : available a n (a (n-1) + a n) := by
    refine ⟨by omega,n-2,n,by omega,le_rfl,?_⟩
    have h3 := pref_step a (n-2)
    have h4 := pref_step a (n-1)
    rw [show n-2+1 = n-1 by omega] at h3
    rw [show n-1+1 = n by omega] at h4
    omega
  exact le_trans ((g.least n (by omega)).2 hav) (by omega)

def density (a : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((range x).filter fun i => x ≤ 2*a (i+1) ∧ a (i+1) ≤ x).card

theorem Greedy.count (g : Greedy a) (n : ℕ) : density a (a n) ≤ n := by
  unfold density
  apply le_trans (b := (range n).card) _ (card_range n).le
  apply card_le_card
  intro i hi
  exact mem_range.mpr (g.inc.le_iff_le.mp (mem_filter.mp hi).2.2)

theorem Greedy.growth (g : Greedy a)
    (starter : Good (density a) 13) (build : Scales (density a))
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) ≤ (n : ℝ) ^ ((18:ℝ)/13 + ε) :=
  Hof423.growth a starter build g.index g.count ε he

#print axioms Greedy.closed
#print axioms Greedy.double
#print axioms Greedy.growth
end Hof423

open Finset
namespace Hof423
set_option maxHeartbeats 900000

-- The ranks along each row decrease. A short adjacent pair is
-- determined by its first rank and the drop to the second rank.
private theorem rankGrid (m N t : ℕ) (r : ℕ → ℕ → ℕ)
    (bound : ∀ i < m, r i 0 ≤ N)
    (desc : ∀ i < m, ∀ j < m, r i (j+1) < r i j)
    (uniq : ∀ i < m, ∀ j < m, ∀ u < m, ∀ v < m,
      r i j = r u v → r i (j+1) = r u (v+1) → i = u ∧ j = v)
    (lt : ∀ i < m, ∀ j < m, r i j < N) :
    m*m*t ≤ m*N + N*t*t := by
  let s := range m ×ˢ range m
  let drop := fun p : ℕ × ℕ => r p.1 p.2 - r p.1 (p.2+1)
  let short := s.filter fun p => drop p < t
  have small : short.card ≤ N*t := by
    rw [← card_range N, ← card_range t, ← card_product]
    apply card_le_card_of_injOn (fun p => (r p.1 p.2,drop p))
    · rintro ⟨i,j⟩ h
      simp only [short,s,mem_coe,mem_filter,mem_product,mem_range] at h ⊢
      exact ⟨lt i h.1.1 j h.1.2,h.2⟩
    · rintro ⟨i,j⟩ h ⟨u,v⟩ k he
      simp only [short,s,mem_coe,mem_filter,mem_product,mem_range,drop,Prod.mk.injEq] at h k he
      have di := desc i h.1.1 j h.1.2
      have du := desc u k.1.1 v k.1.2
      obtain ⟨rfl,rfl⟩ := uniq i h.1.1 j h.1.2 u k.1.1 v k.1.2 he.1 (by omega)
      rfl
  have tot : ∑ p ∈ s, drop p ≤ m*N := by
    unfold s
    rw [sum_product]
    calc
      _ ≤ ∑ _i ∈ range m, N := by
        apply sum_le_sum
        intro i hi
        have row : ∀ k ≤ m, (∑ j ∈ range k, drop (i,j)) + r i k = r i 0 := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ]
            have hd := desc i (mem_range.mp hi) k hk
            have he := ih (by omega)
            change _ + (r i k - r i (k+1)) + _ = _
            omega
        have := row m le_rfl
        have := bound i (mem_range.mp hi)
        omega
      _ = _ := by simp
  have h : ∑ _p ∈ s, t ≤ ∑ p ∈ s, (drop p + if drop p < t then t else 0) := by
    apply sum_le_sum
    intro p _
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  have hs : s.card = m*m := by simp [s]
  rw [hs] at h
  exact h.trans (Nat.add_le_add tot (Nat.mul_le_mul_right t small))

variable {a : ℕ → ℕ}

theorem Greedy.grid (g : Greedy a) {t : ℕ} (ht : 0 < t) :
    a (t^3) ≤ pref a (4*t^2) := by
  classical
  by_contra! h
  let m := 2*t^2
  let r := fun i j => Function.invFun a (pref a (m+1+i) - pref a j)
  have rep (i j : ℕ) (hj : j ≤ m) : a (r i j) = pref a (m+1+i) - pref a j :=
    Function.invFun_eq (g.closed (show j < m+1+i by omega))
  have bd (i : ℕ) (hi : i < m) (j : ℕ) (hj : j ≤ m) : r i j < t^3 := by
    apply g.inc.lt_iff_lt.mp
    rw [rep i j hj]
    have hl : m+1+i ≤ 4*t^2 := by unfold m at *; omega
    exact (Nat.sub_le _ _).trans_lt ((g.pref_inc.monotone hl).trans_lt h)
  have de (i : ℕ) (_hi : i < m) (j : ℕ) (hj : j < m) : r i (j+1) < r i j := by
    apply g.inc.lt_iff_lt.mp
    rw [rep i (j+1) hj, rep i j hj.le]
    have := g.pref_inc (show j+1 < m+1+i by omega)
    have := g.pref_inc (show j < j+1 by omega)
    omega
  have one (i u j v : ℕ) (hj : j < m) (hv : v < m)
      (e : r i j = r u v) (e' : r i (j+1) = r u (v+1)) : i = u ∧ j = v := by
    have k := congrArg a e
    have l := congrArg a e'
    rw [rep i j hj.le,rep u v hv.le] at k
    rw [rep i (j+1) hj, rep u (v+1) hv] at l
    have p := g.pref_inc (show j+1 < m+1+i by omega)
    have q := g.pref_inc (show v+1 < m+1+u by omega)
    have := pref_step a j
    have := pref_step a v
    have h1 : j+1 = v+1 := g.inc.injective (by omega)
    have h2 : j = v := by omega
    subst v
    have h3 : m+1+i = m+1+u := g.pref_inc.injective (by omega)
    omega
  have z := rankGrid m (t^3) t r (fun i hi => (bd i hi 0 (Nat.zero_le _)).le) de
    (fun i _ j hj u _ v hv => one i u j v hj hv) (fun i hi j hj => bd i hi j hj.le)
  unfold m at z
  nlinarith [show 0 < t^5 by positivity]

theorem Greedy.prefUpper (g : Greedy a) (n : ℕ) : pref a n ≤ n*a n := by
  unfold pref
  calc
    _ ≤ ∑ _i ∈ range n, a n :=
      sum_le_sum fun i hi => g.inc.monotone (mem_range.mp hi)
    _ = _ := by simp

private theorem cubeChoice (n : ℕ) (h : 0 < n) :
    ∃ k : ℕ, k^3 < n ∧ n ≤ (k+1)^3 := by
  have ex : ∃ t : ℕ, n ≤ t^3 := ⟨n,Nat.le_self_pow (by decide) n⟩
  have h1 := Nat.find_spec ex
  have h2 : Nat.find ex ≠ 0 := by
    intro hh
    rw [hh] at h1
    simp at h1
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h2
  rw [hk] at h1
  exact ⟨k,lt_of_not_ge (Nat.find_min ex (show k < Nat.find ex by omega)),h1⟩

theorem Greedy.cubic (g : Greedy a) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, a n ≤ C*n^3 := by
  let b : ℕ := 16^4
  let C := a (b^3) + 1
  refine ⟨C, by unfold C; omega, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, g.zero]
    by_cases hb : n ≤ b^3
    · have q : 0 < n^3 := by positivity
      exact (g.inc.monotone hb).trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right C q))
    obtain ⟨k,lo,hi⟩ := cubeChoice n (by omega)
    have hk : b ≤ k := by
      by_contra! hz
      exact hb (hi.trans (Nat.pow_le_pow_left hz 3))
    have hk1 : 17 ≤ k := le_trans (by decide : 17 ≤ 16^4) hk
    let m := 4*(k+1)^2
    have hm : m ≤ 16*k^2 := by
      unfold m
      nlinarith [Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 2]
    have hm' : m < n := by
      apply lt_of_le_of_lt hm
      apply lt_trans _ lo
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
        Nat.mul_lt_mul_of_pos_right (show 16 < k by omega) (show 0 < k^2 by positivity)
    have h4 : m^4 ≤ n^3 := by
      calc
        _ ≤ (16*k^2)^4 := Nat.pow_le_pow_left hm _
        _ = 16^4*k^8 := by ring
        _ ≤ k*k^8 := Nat.mul_le_mul_right _ hk
        _ = (k^3)^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_left lo.le _
    calc
      _ ≤ a ((k+1)^3) := g.inc.monotone hi
      _ ≤ pref a m := g.grid (by omega)
      _ ≤ m*a m := g.prefUpper m
      _ ≤ m*(C*m^3) := Nat.mul_le_mul_left _ (ih m hm')
      _ = C*m^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left C h4

-- At least 1/26 of x remains available to subtract low prefixes.
theorem Greedy.high (g : Greedy a) {x : ℕ} (hx : pref a 3 ≤ x) :
    ∃ n, pref a n ≤ x ∧ 7*x ≤ 13*pref a n := by
  have ex : ∃ n, x < pref a n := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self _)
    (g.pref_inc.id_le _)⟩
  have top := Nat.find_spec ex
  have h3 : 3 < Nat.find ex := g.pref_inc.lt_iff_lt.mp (hx.trans_lt top)
  let n := Nat.find ex - 1
  have hs : n+1 = Nat.find ex := by unfold n; omega
  have hn : 3 ≤ n := by omega
  rw [← hs, pref_step] at top
  refine ⟨n, le_of_not_gt (Nat.find_min ex (by omega)), ?_⟩
  have hav : available a n (a (n-1)+a n) := by
    have hp := g.index (n-1)
    refine ⟨by omega,n-2,n,by omega,le_rfl,?_⟩
    have h1 := pref_step a (n-1)
    have h2 := pref_step a (n-2)
    rw [show n-1+1=n by omega] at h1
    rw [show n-2+1=n-1 by omega] at h2
    omega
  have up : a (n+1) ≤ a (n-1)+a n := (g.least n (by omega)).2 hav
  have d1 := g.double (n := n-1) (by omega)
  have d2 := g.double (n := n-2) (by omega)
  have p1 := pref_step a (n-1)
  have p2 := pref_step a (n-2)
  have p3 := pref_step a (n-3)
  rw [show n-1+1=n by omega] at d1 p1
  rw [show n-2+1=n-1 by omega] at d2 p2
  rw [show n-3+1=n-2 by omega] at p3
  omega

theorem Greedy.localWindow (g : Greedy a) {x k : ℕ} (hx : pref a 3 ≤ x)
    (low : 26 * pref a k ≤ x) : k+1 ≤ density a x := by
  classical
  obtain ⟨n,h1,h2⟩ := g.high hx
  have hp : 0 < x := lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le (pref a 0))
    (g.pref_inc (by decide : 0 < 3))) hx
  have hk : k < n := g.pref_inc.lt_iff_lt.mp (by omega)
  let r := fun i => Function.invFun a (pref a n - pref a i)
  have rep (i : ℕ) (hi : i ≤ k) : a (r i) = pref a n - pref a i :=
    Function.invFun_eq (g.closed (show i < n by omega))
  have pos (i : ℕ) (hi : i ≤ k) : 0 < r i := by
    have := rep i hi
    have h := g.pref_inc (hi.trans_lt hk)
    by_contra! h0
    rw [show r i = 0 by omega,g.zero] at this
    omega
  unfold density
  rw [← card_range (k+1)]
  apply card_le_card_of_injOn (fun i => r i - 1)
  · intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    have := pos i h
    have ha := g.index (r i)
    have hb := rep i h
    have hc := g.pref_inc.monotone (show i ≤ k from h)
    simp only [mem_coe,mem_filter,mem_range,show r i - 1 + 1 = r i by omega]
    omega
  · intro i hi j hj he
    have p := Nat.le_of_lt_succ (mem_range.mp hi)
    have q := Nat.le_of_lt_succ (mem_range.mp hj)
    have pi := pos i p
    have pj := pos j q
    have eq : r i = r j := by change r i - 1 = r j - 1 at he; omega
    have hh := congrArg a eq
    rw [rep i p,rep j q] at hh
    have := g.pref_inc (show i < n by omega)
    have := g.pref_inc (show j < n by omega)
    exact g.pref_inc.injective (by omega)

theorem Greedy.localFourth (g : Greedy a) :
    ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, pref a 3 ≤ x → x < C*(density a x)^4 := by
  obtain ⟨C,hC,h⟩ := g.cubic
  refine ⟨26*C,by positivity,?_⟩
  intro x hx
  by_contra! contra
  have small : 26*pref a (density a x) ≤ x := by
    let k := density a x
    calc
      _ ≤ 26*(k*a k) := Nat.mul_le_mul_left 26 (g.prefUpper k)
      _ ≤ 26*(k*(C*k^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h k))
      _ = 26*C*k^4 := by ring
      _ ≤ x := contra
  have := g.localWindow hx small
  omega

theorem Greedy.startAt (g : Greedy a) (b : ℕ) (hb : 5 ≤ b) :
    Good (density a) b := by
  obtain ⟨C,hC,h⟩ := g.localFourth
  refine ⟨max (pref a 3) (C^5), ?_⟩
  intro x hx
  let d := density a x
  have hu : x < C*d^4 := h x (by omega)
  have hd : C ≤ d := by
    by_contra! hlt
    have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlt.le 4)
    have h2 : C*C^4 = C^5 := by ring
    omega
  have hpow : x ≤ d^b := by
    calc
      _ ≤ C*d^4 := hu.le
      _ ≤ d*d^4 := Nat.mul_le_mul_right _ hd
      _ = d^5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hb
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : 0 < C^5) (by omega)
  have l := Real.log_le_log (by exact_mod_cast hx0 : 0 < (x:ℝ))
      (by exact_mod_cast hpow : (x:ℝ) ≤ (d:ℝ)^b)
  rw [Real.log_pow] at l
  exact l

theorem Greedy.starter (g : Greedy a) : Good (density a) 13 := by
  simpa using g.startAt 13 (by decide)

theorem Greedy.growthOfScales (g : Greedy a)
    (build : Scales (density a)) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n : ℝ) ≤ (n : ℝ)^((18:ℝ)/13 + ε) :=
  g.growth g.starter build ε he

#print axioms Greedy.grid
#print axioms Greedy.localFourth
#print axioms Greedy.starter
#print axioms Greedy.growthOfScales
end Hof423

open Real Finset
namespace Hof423
set_option maxHeartbeats 900000
variable {a : ℕ → ℕ} {p η : ℝ}

-- Good controls *all* sufficiently long low prefixes, with constant one.
theorem Greedy.lowPrefix (g : Greedy a) (good : Good (density a) p) (hp : 0 < p) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → log (pref a m) ≤ (p+1)*log m := by
  obtain ⟨N,hN⟩ := good
  refine ⟨max 2 N,?_⟩
  intro m hm
  have hu := g.index m
  have h := hN (a m) (by omega)
  have ma : (1:ℝ) < a m := by exact_mod_cast (show 1 < a m by omega)
  have d0 : 0 < (density a (a m) : ℝ) := by
    by_contra! hz
    rw [le_antisymm hz (by positivity),log_zero,mul_zero] at h
    exact (log_pos ma).not_ge h
  have h' := h.trans (mul_le_mul_of_nonneg_left (log_le_log d0
    (by exact_mod_cast g.count m : (density a (a m):ℝ) ≤ m)) hp.le)
  have pm : 0 < (pref a m : ℝ) := by
    exact_mod_cast (show 0 < pref a m from (show 0 < m by omega).trans_le (g.pref_inc.id_le m))
  have ub := log_le_log pm (by exact_mod_cast g.prefUpper m : (pref a m : ℝ) ≤ m*(a m:ℝ))
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [log_mul mp.ne' (by linarith)] at ub
  linarith

theorem logFloor (y : ℝ) (hy : 0 ≤ y) :
    0 < ⌊exp y⌋₊ ∧ y - log 2 ≤ log (⌊exp y⌋₊:ℝ) ∧ log (⌊exp y⌋₊:ℝ) ≤ y := by
  have h := Nat.floor_pos.mpr (Real.one_le_exp hy)
  have hm : (1:ℝ) ≤ ⌊exp y⌋₊ := by exact_mod_cast h
  have hl := log_le_log (exp_pos y)
    (show exp y ≤ 2 * (⌊exp y⌋₊:ℝ) by linarith [Nat.lt_floor_add_one (exp y)])
  rw [log_exp, log_mul (by norm_num) (by linarith)] at hl
  have hu := log_le_log (by linarith : 0 < (⌊exp y⌋₊:ℝ)) (Nat.floor_le (exp_pos y).le)
  rw [log_exp] at hu
  exact ⟨h,by linarith,hu⟩

-- The high block is summarized by t = log(minimum step), j = log(cardinality).
noncomputable def lowSize (p η Z t j : ℝ) : ℕ :=
  ⌊exp ((13*t + 8*j - 14*(η*Z))/(13*p+18))⌋₊

theorem chooseSize {Z t j : ℝ}
    (hp : 18/13 + 1000*η ≤ p) (pu : p ≤ 13) (he : 0 < η)
    (hz : 0 ≤ Z) (ht : 0 ≤ t) (hj : 0 ≤ j)
    (hl : (1-η)*Z ≤ t+j) (hu : t+j ≤ Z) (big : 187*log 2 ≤ η*Z) :
    let m := lowSize p η Z t j
    0 < m ∧ Z ≤ 187*log m ∧
    13*t+8*j-15*η*Z ≤ (13*p+18)*log m ∧
    (13*p+18)*log m ≤ 13*t+8*j-14*(η*Z) ∧
    (p+1)*log m + log 4 ≤ Z := by
  let b := 13*p+18
  let y := (13*t+8*j-14*(η*Z))/b
  have bh : 0 < b := by unfold b; linarith
  have bu : b ≤ 187 := by unfold b; linarith
  have small : 50*η*Z ≤ Z := by
    nlinarith [mul_le_mul_of_nonneg_right (show 50*η ≤ 1 by linarith) hz]
  have hy : 0 ≤ y := div_nonneg (by linarith) bh.le
  have hy' : b*y = 13*t+8*j-14*(η*Z) := mul_div_cancel₀ _ bh.ne'
  obtain ⟨h0,h1,h2⟩ := logFloor y hy
  let m := ⌊exp y⌋₊
  have h3 : 0 ≤ log m := log_natCast_nonneg m
  have lo : 13*t+8*j-15*η*Z ≤ b*log m := by
    have l := mul_le_mul_of_nonneg_left h1 bh.le
    have d := mul_le_mul_of_nonneg_right bu (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    change b*(y-log 2) ≤ b*log m at l
    linarith
  have up : b*log m ≤ 13*t+8*j-14*(η*Z) :=
    (mul_le_mul_of_nonneg_left h2 bh.le).trans_eq hy'
  have grow : Z ≤ 187*log m := by
    linarith [mul_le_mul_of_nonneg_right bu h3]
  refine ⟨h0,grow,lo,up,?_⟩
  change (p+1)*log m + log 4 ≤ Z
  have l4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  unfold b at up
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem eventualLog (C : ℝ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x → C ≤ log x := by
  obtain ⟨N,h⟩ := exists_nat_gt (exp C)
  refine ⟨N, fun x hx => ?_⟩
  have he : exp C ≤ (x:ℝ) := h.le.trans (by exact_mod_cast hx)
  exact (le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

-- High endpoints at indices u+1,...,u+J.
structure High (a : ℕ → ℕ) (x u J L : ℕ) : Prop where
  hj : 0 < J
  hl : 0 < L
  step : L ≤ a (u+1)
  left : 3*x ≤ 4*pref a (u+1)
  right : pref a (u+J) ≤ x
  width : J*L ≤ x

def HighBlocks (a : ℕ → ℕ) : Prop :=
  ∀ p η : ℝ, 0 < η → 18/13 + 1000*η ≤ p → p ≤ 13 → Good (density a) p →
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x → ∃ u J L : ℕ, High a x u J L ∧
      (1-η)*log x ≤ (p+1)*log J ∧ (1-η)*log x ≤ log L + log J

-- Scale-independent finite collision data. Only the moment loss depends on η.
structure Cross (a : ℕ → ℕ) (x J L m : ℕ) (η : ℝ) where
  lags : Finset ℕ
  values : Finset ℕ
  freq : ℕ → ℝ
  mass : ℕ → ℝ
  T : ℝ
  U : ℝ
  ht : 0 < T
  hu : 0 < U
  span : lags.card * L ≤ pref a m
  moments : 26 * log 2 + 2 * log T + log U ≤ (10+η)*log m
  witness : ∀ i ∈ lags, 0 < mass i → Lag (range m) J T U (mass i)
  support : values.card ≤ density a x
  total : ∑ i ∈ values, freq i = (J:ℝ)*m
  split : ∑ i ∈ values, freq i ^ 2 ≤ (J:ℝ)*m + 2 * ∑ i ∈ lags, mass i

def FiniteInput (a : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ x u J L m : ℕ, N ≤ m →
    High a x u J L → 4*pref a m ≤ x → Nonempty (Cross a x J L m η)

theorem Greedy.assemble (g : Greedy a) (high : HighBlocks a)
    (finite : FiniteInput a) : Scales (density a) := by
  intro p η he hp pu good
  have pp : 0 < p := by linarith
  obtain ⟨A,ha⟩ := high p η he hp pu good
  obtain ⟨B,hb⟩ := finite η he
  obtain ⟨C,hc⟩ := g.lowPrefix good pp
  let N := max 1 (max B C)
  obtain ⟨Y,hy⟩ := eventualLog (max (187*log 2 / η) (max (log 3 / η) (187*log N)))
  refine ⟨max A Y,?_⟩
  intro x hx
  have ht := hy x (by omega)
  rw [max_le_iff,max_le_iff,div_le_iff₀ he,div_le_iff₀ he] at ht
  obtain ⟨u,J,L,H,hj,hl⟩ := ha x (by omega)
  have lj : 0 < (J:ℝ) := by exact_mod_cast H.hj
  have ll : 0 < (L:ℝ) := by exact_mod_cast H.hl
  have hu := log_le_log (mul_pos lj ll) (by exact_mod_cast H.width : (J:ℝ)*L ≤ x)
  rw [log_mul lj.ne' ll.ne',add_comm] at hu
  let m := lowSize p η (log x) (log L) (log J)
  obtain ⟨hm,grow,lo,up,fit⟩ := chooseSize hp pu he (log_natCast_nonneg x)
    (log_natCast_nonneg L) (log_natCast_nonneg J) hl hu (by linarith [ht.1])
  change log x ≤ 187*log m at grow
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have pn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by unfold N; omega)
  have nm : N ≤ m := by
    have h : (N:ℝ) ≤ m := (log_le_log_iff pn pm).mp (by linarith [ht.2.2])
    exact_mod_cast h
  have cv := hc m (by unfold N at nm; omega)
  have pv : 0 < (pref a m:ℝ) := pm.trans_le (by exact_mod_cast g.pref_inc.id_le m)
  have px : 0 < (x:ℝ) := (mul_pos lj ll).trans_le (by exact_mod_cast H.width)
  change (p+1)*log m + log 4 ≤ log x at fit
  have fits : 4*pref a m ≤ x := by
    have h : 4*(pref a m:ℝ) ≤ x := by
      apply (log_le_log_iff (by positivity) px).mp
      rw [log_mul (by norm_num) pv.ne']
      linarith
    exact_mod_cast h
  obtain ⟨F⟩ := hb x u J L m (by unfold N at nm; omega) H fits
  have lm : log m ≤ log x := by
    nlinarith [log_natCast_nonneg m,log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  refine ⟨log_natCast_nonneg x,by linarith [ht.2.1],⟨{
    s := range m, lags := F.lags, values := F.values, freq := F.freq, mass := F.mass,
    J := J, T := F.T, U := F.U, t := log L, hm := by simpa using pm,
    hj := lj, ht := F.ht, hu := F.hu, bandSize := hj, length := hl,
    rounding := by rw [card_range]; exact lo
    scale := by rw [card_range]; exact up
    lagSize := ?_
    moments := ?_
    witness := F.witness
    support := F.support
    total := by simpa using F.total
    split := by simpa using F.split }⟩⟩
  · intro hk
    rw [card_range]
    have h := log_le_log (mul_pos hk ll)
      (by exact_mod_cast F.span : (F.lags.card:ℝ)*L ≤ pref a m)
    rw [log_mul hk.ne' ll.ne'] at h
    linarith [mul_nonneg he.le (log_natCast_nonneg x)]
  · rw [card_range]
    linarith [F.moments,mul_le_mul_of_nonneg_left lm he.le]

#print axioms Greedy.assemble
end Hof423

open Finset Real
namespace Hof423
set_option maxHeartbeats 1200000
variable {a : ℕ → ℕ}

-- Quantitative suffix selection, independent of convexity.
theorem suffix (a : ℕ → ℕ) (b : ℕ) (k : ℕ) (hk : 0 < k) :
    ∃ u J : ℕ, b ≤ u ∧ 0 < J ∧ u+J=b+k ∧
    (pref a (b+k):ℝ) ≤ pref a b + (1+log k)*((J:ℝ)*a (u+1)) := by
  induction k generalizing b with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      refine ⟨b,1,le_rfl,by decide,rfl,?_⟩
      simp [pref_step]
    obtain ⟨u,J,hu,hj,eq,h⟩ := ih (b+1) (by omega)
    rw [pref_step a b,show b+1+k=b+(k+1) by omega,Nat.cast_add] at h
    have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    have kp' : 0 < ((k+1:ℕ):ℝ) := by positivity
    have hl := log_le_sub_one_of_pos (div_pos kp kp')
    rw [log_div kp.ne' kp'.ne',le_sub_iff_add_le,le_div_iff₀ kp'] at hl
    have ratio : 1 ≤ (log (↑(k+1:ℕ):ℝ)-log k)*((k+1:ℕ):ℝ) := by
      push_cast at hl ⊢
      linarith
    let W := max (((k+1:ℕ):ℝ)*a (b+1)) ((J:ℝ)*a (u+1))
    have h1 : ((k+1:ℕ):ℝ)*a (b+1) ≤ W := le_max_left _ _
    have h2 : (J:ℝ)*a (u+1) ≤ W := le_max_right _ _
    have gap := sub_nonneg.mpr (log_le_log kp (by push_cast; linarith : (k:ℝ) ≤ ((k+1:ℕ):ℝ)))
    have cost : (a (b+1):ℝ) ≤ (log (↑(k+1:ℕ):ℝ)-log k)*W := by
      linarith [mul_le_mul_of_nonneg_left h1 gap,
        mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg (α:=ℝ) (a (b+1)))]
    have ans : (pref a (b+(k+1)):ℝ) ≤ pref a b + (1+log (↑(k+1:ℕ):ℝ))*W := by
      linarith only [h,cost,mul_le_mul_of_nonneg_left h2
        (by linarith [log_natCast_nonneg k] : 0 ≤ 1+log k)]
    unfold W at ans
    rcases le_total (((k+1:ℕ):ℝ)*a (b+1)) ((J:ℝ)*a (u+1)) with ha|ha
    · rw [max_eq_right ha] at ans
      exact ⟨u,J,by omega,hj,by omega,ans⟩
    · rw [max_eq_left ha] at ans
      exact ⟨b,k+1,le_rfl,by omega,rfl,ans⟩

theorem Greedy.lengthBound (g : Greedy a) (u J : ℕ) :
    pref a u + J*a (u+1) ≤ pref a (u+J) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← Nat.add_assoc, pref_step, Nat.succ_mul]
    have := g.inc.monotone (show u+1 ≤ u+J+1 by omega)
    omega

theorem Greedy.prefixMass (g : Greedy a) (n : ℕ) :
    density a (a n)*a n ≤ 2*pref a n := by
  let s := (range (a n)).filter fun i => a n ≤ 2*a (i+1) ∧ a (i+1) ≤ a n
  have ss : s ⊆ range n := by
    intro i hi
    exact mem_range.mpr (g.inc.le_iff_le.mp (mem_filter.mp hi).2.2)
  calc
    _ = ∑ _i ∈ s, a n := by rw [sum_const,smul_eq_mul]; rfl
    _ ≤ ∑ i ∈ s, 2*a (i+1) := sum_le_sum fun _ hi => (mem_filter.mp hi).2.1
    _ ≤ ∑ i ∈ range n, 2*a (i+1) := sum_le_sum_of_subset_of_nonneg ss (by intros; omega)
    _ = _ := by rw [← mul_sum]; rfl

theorem Greedy.topStep (g : Greedy a) {p : ℝ} (hp : 0 < p)
    {n x : ℕ} (hn : 0 < n) (hs : pref a n ≤ x)
    (good : log (a n) ≤ p * log (density a (a n))) :
    (p+1)*log (a n) ≤ p*(log x + log 2) := by
  have ha : 0 < (a n:ℝ) := by exact_mod_cast hn.trans_le (g.index n)
  have hx : 0 < (x:ℝ) := by exact_mod_cast hn.trans_le ((g.pref_inc.id_le _).trans hs)
  have hd : 0 < (density a (a n):ℝ) := by
    by_cases hz : density a (a n) = 0
    · simp only [hz,Nat.cast_zero,log_zero,mul_zero] at good
      -- A zero count is impossible at a positive term.
      have hm := g.index n
      have mem : n-1 ∈ ((range (a n)).filter fun i => a n ≤ 2*a (i+1) ∧ a (i+1) ≤ a n) := by
        simp only [mem_filter,mem_range,show n-1+1=n by omega]
        omega
      exact absurd (card_pos.mpr ⟨_,mem⟩) (by change ¬0 < density a (a n); omega)
    · exact_mod_cast Nat.pos_of_ne_zero hz
  have count := (g.prefixMass n).trans (Nat.mul_le_mul_left 2 hs)
  have h := log_le_log (mul_pos hd ha) (by exact_mod_cast count :
    (density a (a n):ℝ)*a n ≤ 2*x)
  rw [log_mul hd.ne' ha.ne',log_mul (by norm_num) hx.ne'] at h
  linarith [mul_le_mul_of_nonneg_left h hp.le]

private theorem highNumerics {Z p η : ℝ}
    (he : 0 < η) (hz : 0 ≤ Z) (pp : 0 < p) (pu : p ≤ 13)
    (big : 14*log 16 + 13*log 2 ≤ Z)
    (cost : log 8 - log (η/100) + η/100 ≤ η/100*Z)
    (loss : 13*log 2 ≤ η/100*Z) :
    (p+1)*log 16 + p*log 2 ≤ Z ∧
    (p+1)*(log 8+log (1+Z)) + p*log 2 ≤ η*Z ∧
    log 8 + log (1+Z) ≤ η*Z := by
  have l2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have l16 := log_nonneg (by norm_num : (1:ℝ) ≤ 16)
  have h := log_le_sub_one_of_pos (show 0 < η/100*(1+Z) by positivity)
  rw [log_mul (by positivity) (by positivity)] at h
  have h' : log 8 + log (1+Z) ≤ 2*(η/100*Z) := by linarith
  have h2 := mul_le_mul_of_nonneg_right pu l2
  have h3 := mul_nonneg he.le hz
  refine ⟨by linarith [mul_le_mul_of_nonneg_right pu l16],?_,by linarith⟩
  linarith [mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ p+1),
    mul_le_mul_of_nonneg_right pu h3]

private theorem selectStart {x n : ℕ}
    (hx : 0 < x) (hn : 7*x ≤ 8*pref a n) :
    ∃ b : ℕ, b < n ∧ 4*pref a b < 3*x ∧ 3*x ≤ 4*pref a (b+1) := by
  have ex : ∃ v : ℕ, 3*x ≤ 4*pref a v := ⟨n,by omega⟩
  have lo := Nat.find_spec ex
  have hi := Nat.find_min' ex (m:=n) (by omega)
  have nz : Nat.find ex ≠ 0 := by
    intro h
    rw [h, show pref a 0 = 0 by simp [pref]] at lo
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have := Nat.find_min ex (m:=b) (by omega)
  rw [hb] at lo
  exact ⟨b,by omega,by omega,lo⟩

theorem Greedy.highBlocks (g : Greedy a) : HighBlocks a := by
  intro p η he hp pu good
  obtain ⟨N,hN⟩ := good
  let C := max (14*log 16 + 13*log 2)
    (max ((log 8 - log (η/100) + η/100)/(η/100)) (13*log 2/(η/100)))
  obtain ⟨Y,hY⟩ := eventualLog C
  refine ⟨max Y (pref a (N+1)),?_⟩
  intro x hx
  have h := hY x (by omega)
  unfold C at h
  rw [max_le_iff,max_le_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at h
  have pp : 0 < p := by linarith
  obtain ⟨hs,hl,hc⟩ := highNumerics he (log_natCast_nonneg x) pp pu h.1
    (by linarith [h.2.1]) (by linarith [h.2.2])
  have ex : ∃ i, x < pref a i := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self _)
    (g.pref_inc.id_le _)⟩
  have top := Nat.find_spec ex
  have hi : N+1 < Nat.find ex := g.pref_inc.lt_iff_lt.mp (by omega)
  let n := Nat.find ex - 1
  have eq : n+1 = Nat.find ex := by unfold n; omega
  have hn : N+1 ≤ n := by omega
  have hn' : pref a n ≤ x := le_of_not_gt (Nat.find_min ex (by omega))
  have hx' : n ≤ pref a n := g.pref_inc.id_le n
  have an := g.index n
  have bound := g.topStep pp (by omega : 0 < n) hn' (hN _ (by omega))
  have px : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have pa : 0 < (a n:ℝ) := by exact_mod_cast (show 0 < a n by omega)
  have short : 16*a n ≤ x := by
    have hh : 16*(a n:ℝ) ≤ x := by
      apply (log_le_log_iff (by positivity) px).mp
      rw [log_mul (by norm_num) pa.ne']
      apply le_of_mul_le_mul_left _ (by linarith : 0 < p+1)
      linarith only [bound,hs]
    exact_mod_cast hh
  rw [← eq,pref_step] at top
  have dbl := g.double (n:=n) (by omega)
  obtain ⟨b,hb,hb',hleft⟩ := selectStart (a:=a) (x:=x) (n:=n) (by omega) (by omega)
  obtain ⟨u,J,hu,hj,heq,his⟩ := suffix a b (n-b) (by omega)
  rw [Nat.add_sub_of_le hb.le] at his heq
  let L := a (u+1)
  have hlp : 0 < L := lt_of_lt_of_le (Nat.succ_pos _) (g.index _)
  have len := g.lengthBound u J
  rw [heq] at len
  have start := g.pref_inc.monotone (show b+1 ≤ u+1 by omega)
  refine ⟨u,J,L,⟨hj,hlp,le_rfl,by omega,by rw [heq]; exact hn',by unfold L; omega⟩,?_⟩
  have pl : 0 < (L:ℝ) := by exact_mod_cast hlp
  have pj : 0 < (J:ℝ) := by exact_mod_cast hj
  have sub : (x:ℝ) ≤ 8*((pref a n:ℝ)-pref a b) := by
    have hh : x + 8*pref a b ≤ 8*pref a n := by omega
    have hh' : (x:ℝ) + 8*pref a b ≤ 8*pref a n := by exact_mod_cast hh
    linarith
  have lg := log_le_log (by exact_mod_cast (show 0 < n-b by omega) : 0 < ((n-b:ℕ):ℝ))
    (by exact_mod_cast (show n-b ≤ x by omega) : ((n-b:ℕ):ℝ) ≤ x)
  have width : (x:ℝ) ≤ 8*(1+log x)*((J:ℝ)*L) := by
    change (pref a n:ℝ) ≤ pref a b + (1+log (↑(n-b:ℕ):ℝ))*((J:ℝ)*L) at his
    linarith only [sub,his,mul_le_mul_of_nonneg_right lg (mul_pos pj pl).le]
  have hh := log_le_log px width
  have nz := log_natCast_nonneg x
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul pj.ne' pl.ne'] at hh
  have tl : L ≤ a n := g.inc.monotone (show u+1 ≤ n by omega)
  have ltop := log_le_log pl (by exact_mod_cast tl : (L:ℝ) ≤ a n)
  constructor
  · linarith only [bound,hl,mul_le_mul_of_nonneg_left ltop (by linarith : 0 ≤ p+1),
      mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ p+1)]
  · linarith only [hc,hh]

theorem Greedy.growthOfFinite (g : Greedy a) (finite : FiniteInput a)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n:ℝ) ≤ (n:ℝ)^((18:ℝ)/13+ε) :=
  g.growthOfScales (g.assemble g.highBlocks finite) ε he

#print axioms Greedy.highBlocks
#print axioms Greedy.growthOfFinite
end Hof423

open Finset Real
namespace Hof423
set_option maxHeartbeats 1600000
abbrev Cell := ℕ × ℕ
def boxes (J m : ℕ) := range J ×ˢ range m
def hits (s : Finset Cell) (f : Cell → ℕ) :=
  (s ×ˢ s).filter fun p => f p.1 = f p.2
def forward (s : Finset Cell) (f : Cell → ℕ) :=
  (hits s f).filter fun p => p.2.1 < p.1.1

theorem freqSq (s : Finset Cell) (f : Cell → ℕ) :
    ∑ v ∈ s.image f, ((s.filter fun p => f p = v).card)^2 = (hits s f).card := by
  have h : Set.MapsTo (fun p : Cell × Cell => f p.1) (hits s f) (s.image f) := by
    intro p hp
    exact mem_image_of_mem f (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise h]
  apply sum_congr rfl
  intro v _
  rw [sq, ← card_product]
  congr 1
  ext ⟨i,j⟩
  simp only [mem_product,mem_filter,hits]
  grind

theorem splitBound (s : Finset Cell) (f : Cell → ℕ)
    (row : ∀ p ∈ s, ∀ q ∈ s, f p = f q → p.1 = q.1 → p = q) :
    (hits s f).card ≤ s.card + 2*(forward s f).card := by
  let y := forward s f
  have sub : hits s f ⊆ (s.image fun p => (p,p)) ∪ y ∪ y.image Prod.swap := by
    rintro ⟨p,q⟩ h
    have hh := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hh.1
    rcases lt_trichotomy q.1 p.1 with l|l|l
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,l⟩))
    · have he := row p hp q hq hh.2 l.symm
      subst q
      exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp))
    · have hy : (q,p) ∈ y := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_product.mpr ⟨hq,hp⟩,hh.2.symm⟩,l⟩
      exact mem_union_right _ (mem_image_of_mem Prod.swap hy)
  have z := (card_le_card sub).trans (card_union_le _ _)
  have h := z.trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  rw [two_mul,← add_assoc]
  exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right card_image_le _) _)

variable {a : ℕ → ℕ} {x u J L m : ℕ}
def value (a : ℕ → ℕ) (u : ℕ) (p : Cell) :=
  pref a (u+1+p.1) - pref a p.2

theorem boxBounds (g : Greedy a) (H : High a x u J L) (low : 4*pref a m ≤ x)
    {p : Cell} (hp : p ∈ boxes J m) :
    p.2 < u+1+p.1 ∧ x ≤ 2*value a u p ∧ value a u p ≤ x := by
  simp only [boxes,mem_product,mem_range] at hp
  have h1 := g.pref_inc (show p.2 < m from hp.2)
  have h2 := g.pref_inc.monotone (show u+1 ≤ u+1+p.1 by omega)
  have h3 := g.pref_inc.monotone (show u+1+p.1 ≤ u+J by omega)
  have h4 := H.left
  have h5 := H.right
  unfold value
  exact ⟨g.pref_inc.lt_iff_lt.mp (by omega),by omega,by omega⟩

theorem valueCount (g : Greedy a) (H : High a x u J L) (low : 4*pref a m ≤ x) :
    ((boxes J m).image (value a u)).card ≤ density a x := by
  classical
  let V := (boxes J m).image (value a u)
  let r := Function.invFun a
  have rep (z : ℕ) (hz : z ∈ V) :
      a (r z) = z ∧ 0 < r z ∧ x ≤ 2*z ∧ z ≤ x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨i,h1,h2⟩ := boxBounds g H low hp
    have hr : a (r (value a u p)) = value a u p := Function.invFun_eq (g.closed i)
    refine ⟨hr,?_,h1,h2⟩
    by_contra! h
    rw [show r (value a u p) = 0 by omega,g.zero] at hr
    unfold value at hr
    have := g.pref_inc i
    omega
  unfold density
  apply card_le_card_of_injOn (fun z => r z - 1)
  · intro z hz
    obtain ⟨h1,h2,h3,h4⟩ := rep z hz
    have := g.index (r z)
    simp only [mem_coe,mem_filter,mem_range,show r z-1+1=r z by omega]
    omega
  · intro z hz v hv eq
    obtain ⟨h1,h2,_⟩ := rep z hz
    obtain ⟨h3,h4,_⟩ := rep v hv
    change r z - 1 = r v - 1 at eq
    rw [show r z = r v by omega] at h1
    omega

theorem valueRow (g : Greedy a) (H : High a x u J L) (low : 4*pref a m ≤ x)
    (p : Cell) (hp : p ∈ boxes J m) (q : Cell) (hq : q ∈ boxes J m)
    (eq : value a u p = value a u q) (e : p.1 = q.1) : p = q := by
  have h := g.pref_inc (boxBounds g H low hp).1
  have k := g.pref_inc (boxBounds g H low hq).1
  unfold value at eq
  rw [e] at eq h
  exact Prod.ext e (g.pref_inc.injective (by omega))

def shifts (a : ℕ → ℕ) (u J k : ℕ) : Finset ℕ :=
  (range (J-k)).image fun i => pref a (u+1+i+k) - pref a (u+1+i)
def lowPairs (a : ℕ → ℕ) (m : ℕ) (D : Finset ℕ) :=
  (boxes m m).filter fun z => pref a z.1 - pref a z.2 ∈ D

theorem natLag (g : Greedy a) {k : ℕ} (hk : 0 < k) :
    StrictMono (fun i => pref a (i+k) - pref a i) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := g.inc (show i+1 < i+k+1 by omega)
  have hp := g.pref_inc (show i < i+k by omega)
  rw [show i+1+k=i+k+1 by omega,pref_step,pref_step a i]
  omega

theorem forwardData (g : Greedy a) (H : High a x u J L) (low : 4*pref a m ≤ x)
    {p q : Cell} (h : (p,q) ∈ forward (boxes J m) (value a u)) :
    let k := p.1 - q.1
    0 < k ∧ k ≤ pref a m / L ∧ (p.2,q.2) ∈ lowPairs a m (shifts a u J k) ∧
    pref a (u+1+q.1+k) - pref a (u+1+q.1) = pref a p.2 - pref a q.2 := by
  obtain ⟨h0,hlt⟩ := mem_filter.mp h
  obtain ⟨hh,eq⟩ := mem_filter.mp h0
  obtain ⟨hp,hq⟩ := mem_product.mp hh
  have p1 := g.pref_inc (boxBounds g H low hp).1
  change pref a p.2 < pref a (u+1+p.1) at p1
  have q1 := g.pref_inc (boxBounds g H low hq).1
  change pref a q.2 < pref a (u+1+q.1) at q1
  simp only [boxes,mem_product,mem_range] at hp hq
  change q.1 < p.1 at hlt
  change value a u p = value a u q at eq
  unfold value at eq
  let k := p.1-q.1
  have ke : u+1+q.1+k = u+1+p.1 := by unfold k; omega
  have e : pref a (u+1+q.1+k) - pref a (u+1+q.1) = pref a p.2 - pref a q.2 := by
    rw [ke]; omega
  have pk : 0 < k := by unfold k; omega
  refine ⟨pk,?_,?_,e⟩
  · apply (Nat.le_div_iff_mul_le H.hl).mpr
    have l := g.lengthBound (u+1+q.1) k
    have hz := g.pref_inc (show p.2 < m from hp.2)
    have h1 := Nat.mul_le_mul_left k (H.step.trans
      (g.inc.monotone (show u+1 ≤ u+1+q.1+1 by omega)))
    change k*L ≤ pref a m
    omega
  · apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr hp.2,mem_range.mpr hq.2⟩,?_⟩
    exact mem_image.mpr ⟨q.1,mem_range.mpr (show q.1 < J-k by unfold k; omega),e⟩

theorem forwardCount (g : Greedy a) (H : High a x u J L) (low : 4*pref a m ≤ x) :
    (forward (boxes J m) (value a u)).card ≤
      ∑ i ∈ range (pref a m/L), (lowPairs a m (shifts a u J (i+1))).card := by
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun z : Cell × Cell =>
    (⟨z.1.1 - z.2.1 - 1,(z.1.2,z.2.2)⟩ : Σ _ : ℕ, Cell))
  · rintro ⟨p,q⟩ h
    obtain ⟨a1,a2,a3,_⟩ := forwardData g H low h
    refine mem_sigma.mpr ⟨mem_range.mpr (by change p.1-q.1-1 < pref a m/L; omega),?_⟩
    change (p.2,q.2) ∈ lowPairs a m (shifts a u J (p.1-q.1-1+1))
    rwa [show p.1-q.1-1+1=p.1-q.1 by omega]
  · rintro ⟨p,q⟩ h ⟨r,s⟩ f eq
    obtain ⟨k1,_,_,e⟩ := forwardData g H low h
    obtain ⟨k2,_,_,d⟩ := forwardData g H low f
    have hk : p.1-q.1-1 = r.1-s.1-1 := congrArg Sigma.fst eq
    have hp : p.2 = r.2 := congrArg (fun z : Σ _ : ℕ, Cell => z.2.1) eq
    have hq : q.2 = s.2 := congrArg (fun z : Σ _ : ℕ, Cell => z.2.2) eq
    rw [hp,hq,show p.1-q.1=r.1-s.1 by omega] at e
    have same : u+1+q.1 = u+1+s.1 := (natLag g k2).injective (e.trans d.symm)
    exact Prod.ext (Prod.ext (by change p.1 = r.1; omega) hp)
      (Prod.ext (by change q.1 = s.1; omega) hq)

-- A single low prefix and an arbitrary set of positive shifts.
def PrefixInput (a : ℕ → ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ T U : ℝ, 0 < T ∧ 0 < U ∧ 26*log 2 + 2*log T + log U ≤ (10+η)*log m ∧
      ∀ (J : ℕ) (D : Finset ℕ), 0 < J → D.card ≤ J → 0 ∉ D →
        0 < (lowPairs a m D).card →
          Nonempty (Lag (range m) J T U (lowPairs a m D).card)

theorem Greedy.finiteOfPrefix (g : Greedy a) (inp : PrefixInput a) : FiniteInput a := by
  classical
  intro η he
  obtain ⟨N,hN⟩ := inp η he
  refine ⟨N,?_⟩
  intro x u J L m hm H low
  obtain ⟨T,U,ht,hu,mom,allD⟩ := hN m hm
  let s := boxes J m
  let f := value a u
  have size : s.card = J*m := by simp [s,boxes]
  refine ⟨{
    lags := range (pref a m/L)
    values := s.image f
    freq := fun v => ((s.filter fun p => f p = v).card:ℝ)
    mass := fun i => ((lowPairs a m (shifts a u J (i+1))).card:ℝ)
    T := T, U := U, ht := ht, hu := hu
    span := by rw [card_range]; exact Nat.div_mul_le_self _ _
    moments := mom
    witness := ?_
    support := valueCount g H low
    total := ?_
    split := ?_ }⟩
  · intro i _ hpos
    let D := shifts a u J (i+1)
    have hc : D.card ≤ J := card_image_le.trans (by rw [card_range]; omega)
    have hn : 0 ∉ D := by
      intro h
      obtain ⟨v,_,hv⟩ := mem_image.mp h
      have := g.pref_inc (show u+1+v < u+1+v+(i+1) by omega)
      omega
    exact Classical.choice (allD J D H.hj hc hn (by exact_mod_cast hpos))
  · have hs : Set.MapsTo f s (s.image f) := fun _ hi => mem_image_of_mem f hi
    have h := (card_eq_sum_card_fiberwise hs).symm.trans size
    exact_mod_cast h
  · have h := (splitBound s f (valueRow g H low)).trans
      (Nat.add_le_add (le_of_eq size) (Nat.mul_le_mul_left 2 (forwardCount g H low)))
    exact_mod_cast (freqSq s f).le.trans h

theorem Greedy.growthOfPrefix (g : Greedy a) (inp : PrefixInput a)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n:ℝ) ≤ (n:ℝ)^((18:ℝ)/13+ε) :=
  g.growthOfFinite (g.finiteOfPrefix inp) ε he

#print axioms forwardCount
#print axioms Greedy.growthOfPrefix
end Hof423

open Finset Real
namespace Hof423
set_option maxHeartbeats 1500000
noncomputable section
variable (s : Finset ℕ) (z : ℕ → ℤ)

def diffs := (s ×ˢ s).image (fun p => z p.1 - z p.2)
def mult (t : ℤ) : ℝ := ∑ a ∈ s, ∑ b ∈ s, if z a - z b = t then (1:ℝ) else 0
def hist (w : ℕ → ℕ → ℝ) (i : ℕ) (t : ℤ) :=
  ∑ a ∈ s, if z a - z i = t then w a i else 0
def ones : ℕ → ℕ → ℝ := fun _ _ => 1
def wedges (w : ℕ → ℕ → ℝ) (p : ℤ × ℤ) :=
  ∑ i ∈ s, hist s z w i p.1 * hist s z w i p.2

theorem multNN (t : ℤ) : 0 ≤ mult s z t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem multNeg (t : ℤ) : mult s z (-t) = mult s z t := by
  unfold mult
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show z j - z i = -t ↔ z i - z j = t by omega]

theorem histSum (w : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ∈ s) (f : ℤ → ℝ) :
    ∑ t ∈ diffs s z, hist s z w i t * f t =
      ∑ a ∈ s, w a i * f (z a - z i) := by
  simp only [hist,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have mem : z a-z i ∈ diffs s z := mem_image.mpr ⟨(a,i),mem_product.mpr ⟨ha,hi⟩,rfl⟩
  simp [ite_mul,mem]

theorem kernel {i : ℕ} (hi : i ∈ s) (j : ℕ) :
    (∑ t ∈ diffs s z, hist s z ones i t * hist s z ones j t) =
      mult s z (z i-z j) := by
  rw [histSum s z ones hi (hist s z ones j)]
  unfold mult
  refine sum_congr rfl fun a _ => ?_
  simp only [ones,one_mul,hist]
  refine sum_congr rfl fun b _ => ?_
  simp only [show z b-z j=z a-z i ↔ z a-z b=z i-z j by omega]

theorem sumWedges (w : ℕ → ℕ → ℝ) (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ diffs s z ×ˢ diffs s z, wedges s z w p * f p =
    ∑ i ∈ s, ∑ a ∈ s, ∑ b ∈ s, w a i * w b i * f (z a-z i,z b-z i) := by
  simp only [wedges,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_product]
  simp only [mul_assoc, ← mul_sum]
  rw [histSum s z w hi (fun t => ∑ v ∈ diffs s z, hist s z w i v * f (t,v))]
  simp only [histSum s z w hi (fun v => f (_,v))]

def cube := ∑ a ∈ s, ∑ b ∈ s, mult s z (z a-z b)^2
def six := ∑ p ∈ diffs s z ×ˢ diffs s z,
  mult s z p.1 * mult s z p.2 * mult s z (p.1-p.2)

theorem wedgeSquares :
    ∑ p ∈ diffs s z ×ˢ diffs s z, wedges s z ones p ^ 2 = cube s z := by
  unfold wedges
  rw [gramExpand s (diffs s z ×ˢ diffs s z)
    (fun i p => hist s z ones i p.1 * hist s z ones i p.2)]
  unfold cube
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  rw [← kernel s z hi j,sq,sum_mul_sum,sum_product]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem regroup (w : ℕ → ℕ → ℝ) :
    (∑ t ∈ diffs s z, ∑ i ∈ s, (∑ a ∈ s, w a i * hist s z ones a t)^2) =
    ∑ p ∈ diffs s z ×ˢ diffs s z, wedges s z w p * mult s z (p.1-p.2) := by
  rw [sumWedges s z w (fun p => mult s z (p.1-p.2)),sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [gramExpand s (diffs s z) (fun a t => w a i * hist s z ones a t)]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => ?_
  rw [show z a-z i-(z b-z i)=z a-z b by omega, ← kernel s z ha b, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def popular (δ : ℝ) (a i : ℕ) : ℝ :=
  if δ ≤ mult s z (z a - z i) then 1 else 0
def goodDiff (δ : ℝ) := (diffs s z).filter fun t => δ ≤ mult s z t
def W (δ d : ℝ) := capped s (popular s z δ) d

theorem popularBounds (δ : ℝ) (a i : ℕ) :
    0 ≤ popular s z δ a i ∧ popular s z δ a i ≤ 1 := by
  unfold popular
  split <;> norm_num

theorem wBounds (δ : ℝ) {d : ℝ} (hd : 0 < d) (a i : ℕ) :
    0 ≤ W s z δ d a i ∧ W s z δ d a i ≤ 1 := by
  have h := capRange s (popular s z δ) hd (fun a i => (popularBounds s z δ a i).1) a i
  exact ⟨h.1,h.2.trans (popularBounds s z δ a i).2⟩

theorem capBound (δ : ℝ) {d : ℝ} (hd : 0 < d) :
    ∑ p ∈ diffs s z ×ˢ diffs s z, wedges s z (W s z δ d) p * mult s z (p.1-p.2)^2 ≤
      d * cube s z := by
  rw [sumWedges s z _ (fun p => mult s z (p.1-p.2)^2),sum_comm]
  unfold cube
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun b _ => ?_
  have hd' : deg s (W s z δ d) a ≤ d := by
    unfold W
    rw [capRow s _ hd]
    split <;> linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hd' (sq_nonneg _))
  unfold deg
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [show z a-z i-(z b-z i)=z a-z b by omega]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (wBounds s z δ hd a i).1 (wBounds s z δ hd b i).2)
    (sq_nonneg _)

theorem histZero {t : ℤ} {δ d : ℝ} (hd : 0 < d)
    (ht : ¬ δ ≤ mult s z t) (i : ℕ) : hist s z (W s z δ d) i t = 0 := by
  apply sum_eq_zero
  intro a _
  split
  next he =>
    have h := capRange s (popular s z δ) hd (fun a i => (popularBounds s z δ a i).1) a i
    apply le_antisymm _ h.1
    exact h.2.trans (by simp [popular,he,ht])
  next => rfl

theorem narrow (δ : ℝ) {d : ℝ} (hd : 0 < d) (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ goodDiff s z δ ×ˢ goodDiff s z δ, wedges s z (W s z δ d) p * f p =
    ∑ p ∈ diffs s z ×ˢ diffs s z, wedges s z (W s z δ d) p * f p := by
  apply sum_subset (product_subset_product (filter_subset _ _) (filter_subset _ _))
  rintro ⟨t,v⟩ hm hn
  simp only [mem_product,mem_filter] at hm hn
  by_cases ht : δ ≤ mult s z t
  · have hv : ¬ δ ≤ mult s z v := fun h => hn ⟨⟨hm.1,ht⟩,hm.2,h⟩
    simp [wedges,histZero s z hd hv]
  · simp [wedges,histZero s z hd ht]

theorem tripleBound {δ : ℝ} (hd : 0 < δ) :
    δ^2 * (∑ p ∈ goodDiff s z δ ×ˢ goodDiff s z δ, mult s z (p.1-p.2)) ≤ six s z := by
  unfold six
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (product_subset_product (filter_subset (fun t => δ ≤ mult s z t) (diffs s z))
      (filter_subset (fun t => δ ≤ mult s z t) (diffs s z)))
    (fun i _ _ => mul_nonneg (mul_nonneg (multNN s z i.1) (multNN s z i.2)) (multNN s z _)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h1,h2⟩ := mem_product.mp hi
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mem_filter.mp h1).2 (mem_filter.mp h2).2
    hd.le (multNN s z _)) (multNN s z _)

theorem wedgeBounds (δ : ℝ) {d : ℝ} (hd : 0 < d) (p : ℤ × ℤ) :
    0 ≤ wedges s z (W s z δ d) p ∧ wedges s z (W s z δ d) p ≤ wedges s z ones p := by
  have h (i : ℕ) (t : ℤ) :
      0 ≤ hist s z (W s z δ d) i t ∧ hist s z (W s z δ d) i t ≤ hist s z ones i t := by
    unfold hist
    constructor
    · exact sum_nonneg fun a _ => by split <;> [exact (wBounds s z δ hd a i).1; exact le_rfl]
    · apply sum_le_sum
      intro a _
      split <;> [exact (wBounds s z δ hd a i).2; exact le_rfl]
  exact ⟨sum_nonneg fun i _ => mul_nonneg (h i _).1 (h i _).1,
    sum_le_sum fun i _ => mul_le_mul (h i _).2 (h i _).2 (h i _).1
      ((h i _).1.trans (h i _).2)⟩

theorem shiftsSum (D : Finset ℤ) :
    ∑ t ∈ D, mult s z t =
    ∑ a ∈ s, ∑ i ∈ s, if z a - z i ∈ D then (1:ℝ) else 0 := by
  unfold mult
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem popularMass (D : Finset ℤ) {M J δ : ℝ} (hd : 0 < δ)
    (he : M = ∑ t ∈ D, mult s z t) (hJ : (D.card:ℝ) ≤ J) (eq : 2*J*δ=M) :
    M/2 ≤ ∑ a ∈ s, ∑ i ∈ s, popular s z δ a i := by
  let P := D.filter fun t => δ ≤ mult s z t
  have h : M ≤ (∑ t ∈ P, mult s z t) + D.card*δ := by
    rw [he]
    unfold P
    rw [sum_filter, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split <;> linarith
  have h' : M/2 ≤ ∑ t ∈ P, mult s z t := by
    linarith [mul_le_mul_of_nonneg_right hJ hd.le]
  rw [shiftsSum] at h'
  apply h'.trans
  refine sum_le_sum fun a _ => sum_le_sum fun i _ => ?_
  split
  next hmem => simp [popular,(mem_filter.mp hmem).2]
  next => exact (popularBounds s z δ a i).1

theorem momentLag (D : Finset ℤ) {M J : ℝ}
    (hm : 0 < (s.card : ℝ)) (hj : 0 < J) (hM : 0 < M)
    (he : M = ∑ t ∈ D, mult s z t) (hJ : (D.card:ℝ) ≤ J) :
    Nonempty (Lag s J (cube s z) (six s z) M) := by
  let δ := M/(2*J)
  let d := M/(8*s.card)
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < δ := by unfold δ; positivity
  let R := fun a i => ∑ t ∈ diffs s z, hist s z ones a t * hist s z ones i t
  let e := fun a i => if a ∈ s then popular s z δ a i else 0
  have h0 : ∀ a t, 0 ≤ hist s z ones a t := fun a t =>
    sum_nonneg fun _ _ => by unfold ones; split <;> norm_num
  have h1 (a i : ℕ) : e a i ≤ popular s z δ a i := by
    unfold e
    split <;> [exact le_rfl; exact (popularBounds s z δ a i).1]
  let b := goodDiff s z δ ×ˢ goodDiff s z δ
  refine ⟨fromGraph s (diffs s z) b (popular s z δ) e R (hist s z ones)
    (wedges s z (W s z δ d)) (fun p => mult s z (p.1-p.2)) (wedges s z ones)
    hm hj hM ?_ h0 h1 ?_ ?_ ?_ (fun _ _ => rfl)
    (fun i => (wedgeBounds s z δ hd i).1) (fun i => multNN s z _)
    (fun i _ => (wedgeBounds s z δ hd i).2) ?_ ?_ (tripleBound s z hp) ?_⟩
  · intro a i
    unfold e
    split <;> [exact (popularBounds s z δ a i).1; exact le_rfl]
  · intro a i
    apply (h1 i a).trans
    unfold popular
    rw [show z i-z a = -(z a-z i) by omega, multNeg]
  · apply (popularMass s z D hp he hJ (by unfold δ; field_simp)).trans
    exact sum_le_sum fun a ha => sum_le_sum fun i _ => by simp [e,ha]
  · intro a i
    by_cases ha : a ∈ s
    · change δ * e a i ≤ R a i
      unfold R
      rw [kernel s z ha]
      simp only [e,if_pos ha,popular]
      split
      next h => rwa [mul_one]
      next => rw [mul_zero]; exact multNN s z _
    · simp only [e,if_neg ha,mul_zero]
      exact sum_nonneg fun t _ => mul_nonneg (h0 a t) (h0 i t)
  · rw [← wedgeSquares]
    exact sum_le_sum_of_subset_of_nonneg
      (product_subset_product (filter_subset _ _) (filter_subset _ _)) (fun _ _ _ => sq_nonneg _)
  · exact (regroup s z (W s z δ d)).trans
      (narrow s z δ hd (fun p => mult s z (p.1-p.2))).symm
  · exact (narrow s z δ hd (fun p => mult s z (p.1-p.2)^2)).le.trans (capBound s z δ hd)

#print axioms momentLag

-- The finite inequality holds for arbitrary signed integer coordinates.
theorem restrictedMoment (D : Finset ℤ) {J : ℝ} (hj : 0 < J)
    (hm : 0 < (s.card : ℝ)) (hJ : (D.card:ℝ) ≤ J) :
    (∑ t ∈ D, mult s z t)^13 ≤ 2^26 * (s.card:ℝ)^8 * J^5 * (cube s z)^2 * six s z := by
  have hc : 0 ≤ cube s z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hu : 0 ≤ six s z := sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (multNN s z _) (multNN s z _)) (multNN s z _)
  rcases (sum_nonneg (s:=D) (fun t _ => multNN s z t)).eq_or_lt with hz|hp
  · rw [← hz,zero_pow (by decide : 13 ≠ 0)]
    positivity
  obtain ⟨w⟩ := momentLag s z D hm hj hp rfl hJ
  exact restricted s w.k w.b w.p w.q w.c w.r hm hj hp hc
    w.hq w.hc w.hr w.cover w.mass w.regroup w.fibres w.triples w.cap

-- Express cube in the usual third-moment form.
theorem cubeEq :
    cube s z = ∑ t ∈ diffs s z, mult s z t ^ 3 := by
  symm
  have h : ∀ t, mult s z t ^ 3 =
      ∑ a ∈ s, ∑ b ∈ s, if z a-z b=t then mult s z t ^ 2 else 0 := by
    intro t
    rw [show mult s z t ^ 3 = mult s z t * mult s z t ^ 2 by ring]
    conv_lhs => lhs; unfold mult
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
  simp_rw [h]
  rw [sum_comm]
  unfold cube
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have mem : z a-z b ∈ diffs s z := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  simp [mem]

def coords (a : ℕ → ℕ) (i : ℕ) : ℤ := pref a i

theorem countPositive (a : ℕ → ℕ) (m : ℕ) (D : Finset ℕ) (hd : 0 ∉ D) :
    ((lowPairs a m D).card:ℝ) =
      ∑ t ∈ D.image Nat.cast, mult (range m) (coords a) t := by
  rw [shiftsSum]
  unfold lowPairs boxes
  rw [card_filter,sum_product]
  push_cast
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have iff : pref a i - pref a j ∈ D ↔ coords a i - coords a j ∈ D.image Nat.cast := by
    unfold coords
    constructor
    · intro h
      have hn : pref a i - pref a j ≠ 0 := fun he => hd (he ▸ h)
      exact mem_image.mpr ⟨_,h,by omega⟩
    · intro h
      obtain ⟨t,ht,eq⟩ := mem_image.mp h
      rwa [show pref a i - pref a j = t by omega]
  simp only [iff]

def Lag.larger {s : Finset ℕ} {J M T U T' U' : ℝ} (w : Lag s J T U M)
    (ht : T ≤ T') (hu : U ≤ U') (hm : 0 < M) : Lag s J T' U' M :=
  { w with
    fibres := w.fibres.trans ht
    triples := w.triples.trans hu
    cap := w.cap.trans (mul_le_mul_of_nonneg_left ht (by positivity)) }

-- Ordered sextuples with equal three-term sums. Index order on the
-- positive side is a,v,j and on the negative side u,b,i.
def tripleEnergy :=
  ∑ a ∈ s, ∑ u ∈ s, ∑ b ∈ s, ∑ v ∈ s, ∑ i ∈ s, ∑ j ∈ s,
    if z a + z v + z j = z u + z b + z i then (1:ℝ) else 0

theorem multSum (f : ℤ → ℝ) :
    ∑ t ∈ diffs s z, mult s z t * f t =
      ∑ a ∈ s, ∑ b ∈ s, f (z a - z b) := by
  simp only [mult,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have h : z a-z b ∈ diffs s z := mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
  simp [ite_mul,h]

theorem sixEq : six s z = tripleEnergy s z := by
  unfold six tripleEnergy
  rw [sum_product]
  simp only [mul_assoc, ← mul_sum]
  rw [multSum s z (fun t => ∑ v ∈ diffs s z, mult s z v * mult s z (t-v))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
  rw [multSum s z (fun v => mult s z (z a-z u-v))]
  refine sum_congr rfl fun b _ => sum_congr rfl fun v _ => ?_
  unfold mult
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [show z i - z j = z a - z u - (z b - z v) ↔
      z a + z v + z j = z u + z b + z i by omega]

#print axioms sixEq

-- The only outside estimates in the final reduction. Both are uniform
-- over increasing, strictly convex integer sequences.
def ConvexMoments : Prop :=
  ∀ θ : ℝ, 0 < θ → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ z : ℕ → ℤ, StrictMono z → StrictMono (fun i => z (i+1) - z i) →
      (∑ t ∈ diffs (range m) z, mult (range m) z t ^ 3) ≤ (m:ℝ)^(3+θ) ∧
      tripleEnergy (range m) z ≤ (m:ℝ)^(4+θ)

theorem Greedy.prefixOfMoments {a : ℕ → ℕ} (g : Greedy a) (cdw : ConvexMoments) :
    PrefixInput a := by
  intro η he
  let θ := η/4
  have ht : 0 < θ := by unfold θ; positivity
  obtain ⟨N,hN⟩ := cdw θ ht
  obtain ⟨Y,hY⟩ := eventualLog (26*log 2/θ)
  refine ⟨max 1 (max N Y),?_⟩
  intro m hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have mono : StrictMono (coords a) := by
    intro i j h
    unfold coords
    exact_mod_cast g.pref_inc h
  have convex : StrictMono (fun i => coords a (i+1) - coords a i) := by
    intro i j h
    have hu : a (i+1) < a (j+1) := g.inc (Nat.succ_lt_succ h)
    simp only [coords,pref_step]
    omega
  obtain ⟨h1,h2⟩ := hN m (by omega) (coords a) mono convex
  rw [← cubeEq] at h1
  rw [← sixEq] at h2
  refine ⟨(m:ℝ)^(3+θ),(m:ℝ)^(4+θ),by positivity,by positivity,?_,?_⟩
  · rw [log_rpow mp,log_rpow mp]
    have h := (div_le_iff₀ ht).mp (hY m (by omega))
    unfold θ at *
    linarith
  · intro J D hj hsize hd hcnt
    have hs : ((D.image (Nat.cast : ℕ → ℤ)).card:ℝ) ≤ J := by
      exact_mod_cast (card_image_le.trans hsize)
    have hpos : 0 < ((lowPairs a m D).card : ℝ) := by exact_mod_cast hcnt
    obtain ⟨w⟩ := momentLag (range m) (coords a) (D.image Nat.cast)
      (by simpa using mp) (by exact_mod_cast hj : 0 < (J:ℝ)) hpos (countPositive a m D hd) hs
    exact ⟨w.larger h1 h2 hpos⟩

theorem Greedy.growthOfMoments {a : ℕ → ℕ} (g : Greedy a) (cdw : ConvexMoments)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (a n:ℝ) ≤ (n:ℝ)^((18:ℝ)/13+ε) :=
  g.growthOfPrefix (g.prefixOfMoments cdw) ε he

#print axioms cubeEq
#print axioms restrictedMoment
#print ConvexMoments
#print Greedy.growthOfMoments
#print axioms Greedy.growthOfMoments
end
end Hof423

open Finset
namespace Hof423
set_option maxHeartbeats 900000
noncomputable section
private def extend (n : ℕ) (prev : ∀ i, i < n → ℕ) : ℕ :=
  if n ≤ 2 then n else
    sInf {b | available (fun i => if hi : i < n then prev i hi else 0) (n-1) b}

def hof (n : ℕ) : ℕ := Nat.strongRecOn (motive := fun _ => ℕ) n extend

theorem available_congr {a b : ℕ → ℕ} {k : ℕ} (eq : ∀ j ≤ k, a j = b j) :
    {v | available a k v} = {v | available b k v} := by
  have hp : ∀ j ≤ k, pref a j = pref b j := by
    intro j hj
    exact sum_congr rfl fun i hi => eq (i+1) (le_trans (mem_range.mp hi) hj)
  ext v
  simp only [Set.mem_setOf_eq,available,eq k le_rfl]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,j,hij,hj,hv⟩
    exact ⟨i,j,hij,hj,by rwa [← hp j hj, ← hp i (by omega)]⟩
  · rintro ⟨i,j,hij,hj,hv⟩
    exact ⟨i,j,hij,hj,by rwa [hp j hj, hp i (by omega)]⟩

theorem hof_init (n : ℕ) (h : n ≤ 2) : hof n = n := by
  unfold hof
  rw [Nat.strongRecOn_eq]
  exact if_pos h

theorem hof_step (n : ℕ) (h : 2 ≤ n) :
    hof (n+1) = sInf {b | available hof n b} := by
  conv_lhs => unfold hof; rw [Nat.strongRecOn_eq]
  unfold extend
  rw [if_neg (by omega : ¬ n+1 ≤ 2),Nat.add_sub_cancel]
  apply congrArg sInf
  apply available_congr
  intro i hi
  rw [dif_pos (by omega)]
  rfl

theorem nonemptyNext {a : ℕ → ℕ} {n : ℕ} (h : 2 ≤ n) (hp : 0 < a (n-1)) :
    {v | available a n v}.Nonempty := by
  refine ⟨a (n-1)+a n,?_⟩
  change available a n _
  refine ⟨by omega,n-2,n,by omega,le_rfl,?_⟩
  have h1 := pref_step a (n-1)
  have h2 := pref_step a (n-2)
  rw [show n-1+1=n by omega] at h1
  rw [show n-2+1=n-1 by omega] at h2
  omega

theorem hof_pos (n : ℕ) (hn : 0 < n) : 0 < hof n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · rwa [hof_init n h]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hex := nonemptyNext (n:=k) (by omega) (ih (k-1) (by omega) (by omega))
    rw [hof_step k (by omega)]
    exact lt_trans (ih k (by omega) (by omega)) (Nat.sInf_mem hex).1

theorem hof_greedy : Greedy hof := by
  refine ⟨hof_init 0 (by decide),hof_init 1 (by decide),hof_init 2 le_rfl,?_⟩
  intro k hk
  rw [hof_step k hk]
  exact ⟨Nat.sInf_mem (nonemptyNext hk (hof_pos _ (by omega))),fun _ h => Nat.sInf_le h⟩

theorem Greedy.unique {a : ℕ → ℕ} (g : Greedy a) : a = hof := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 2
    · rw [hof_init n h]
      rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
      · exact g.zero
      · exact g.one
      · exact g.two
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hg := g.least k (by omega)
    rw [available_congr (k:=k) (a:=a) (b:=hof) (fun j hj => ih j (by omega))] at hg
    exact hg.unique (hof_greedy.least k (by omega))

theorem hof_local : ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, pref hof 3 ≤ x → x < C*(density hof x)^4 :=
  hof_greedy.localFourth

theorem hof_growth (cdw : ConvexMoments) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (hof n:ℝ) ≤ (n:ℝ)^((18:ℝ)/13+ε) :=
  hof_greedy.growthOfMoments cdw ε he

#print axioms hof_greedy
#print axioms Greedy.unique
#print axioms hof_local
#print hof_growth
#print axioms hof_growth
end
end Hof423
