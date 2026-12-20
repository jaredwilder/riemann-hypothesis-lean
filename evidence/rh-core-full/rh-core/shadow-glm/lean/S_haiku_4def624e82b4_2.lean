import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  apply mul_nonneg <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact Nat.cast_nonneg n

#print axioms check_me
