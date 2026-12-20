import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  intro n hn
  have hle : (c : ℝ) ≤ lam n := by
    have := hm 1 n hn
    rwa [h1] at this
  exact lt_of_lt_of_le hc hle

#print axioms check_me
