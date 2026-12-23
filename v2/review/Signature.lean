import Hofstadter423_v2
open Hof423

-- Require a construction of the specified sequence and an explicit growth theorem.
example : Greedy hof := hof_greedy
example (a : ℕ → ℕ) (h : Greedy a) : a = hof := Greedy.unique h
example : ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ, pref hof 3 ≤ x → x < C*(density hof x)^4 := hof_local
example (h : ConvexMoments) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (hof n:ℝ) ≤ (n:ℝ)^((18:ℝ)/13+ε) :=
  hof_growth h ε he

#print Hof423.Greedy
#print Hof423.available
#print Hof423.ConvexMoments
#print Hof423.tripleEnergy
#print Hof423.hof_growth
#print axioms Hof423.hof_growth
