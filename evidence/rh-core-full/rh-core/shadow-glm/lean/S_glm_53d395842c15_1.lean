import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  fun n => mul_nonneg (by simpa using ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg n)

#print axioms check_me
