import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  refine Finset.sum_nonneg fun n _ => ?_; exact ArithmeticFunction.vonMangoldt_nonneg

#print axioms check_me
