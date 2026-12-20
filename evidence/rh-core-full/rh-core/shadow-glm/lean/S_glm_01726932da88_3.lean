import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  intro n
  apply Finset.sum_nonneg
  intro k _
  exact ArithmeticFunction.vonMangoldt_nonneg k

#print axioms check_me
