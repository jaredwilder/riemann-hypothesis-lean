import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) := by
  intro n
  exact mul_nonneg (mg_vm_nonneg_42ade916c3 n) (Nat.cast_nonneg n)

#print axioms check_me
