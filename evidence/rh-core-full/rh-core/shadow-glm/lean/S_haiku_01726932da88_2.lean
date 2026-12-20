import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  refine Finset.sum_nonneg (fun k _ => ?_)
  exact ArithmeticFunction.vonMangoldt_nonneg

#print axioms check_me
