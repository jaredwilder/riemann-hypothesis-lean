import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ m ih => exact add_nonneg ih (ArithmeticFunction.vonMangoldt_nonneg m)

#print axioms check_me
