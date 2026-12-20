import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg n
    simp only [Finset.range_succ, Finset.sum_insert (by omega)]
    exact le_trans ih (by linarith)

#print axioms check_me
