import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  have h := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  exact mul_nonneg h (le_of_lt (Nat.cast_nonneg' n))

#print axioms check_me
