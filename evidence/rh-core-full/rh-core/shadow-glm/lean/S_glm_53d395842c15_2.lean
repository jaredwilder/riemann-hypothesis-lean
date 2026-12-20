import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  fun n => by
  have h1 : (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
  have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact mul_nonneg h1 h2

#print axioms check_me
