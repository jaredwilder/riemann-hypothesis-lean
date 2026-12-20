import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (lam : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (h1 : lam 1 = c) (hm : Monotone lam) : ∀ n : ℕ, 1 ≤ n → 0 < lam n := by
  intro n hn
  calc (0:ℝ) < lam 1 := by
        rw [h1]
        exact hc
    _ ≤ lam n := hm hn

#print axioms check_me
