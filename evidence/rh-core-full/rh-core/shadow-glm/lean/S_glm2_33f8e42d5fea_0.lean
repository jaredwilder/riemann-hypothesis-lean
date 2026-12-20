import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  fun n hn =>
  have hle : lam 1 ≤ lam n := hm (by omega)
  have : (c : ℝ) ≤ lam n := by rwa [h1] at hle
  lt_of_lt_of_le hc this

#print axioms check_me
