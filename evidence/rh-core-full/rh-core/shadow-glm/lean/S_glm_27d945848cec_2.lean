import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  intro x hx
  exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt.cast_nonneg n)

#print axioms check_me
