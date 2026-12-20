import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  apply Finset.sum_nonneg
  intro n _
  exact ArithmeticFunction.vonMangoldt_nonneg n

#print axioms check_me
