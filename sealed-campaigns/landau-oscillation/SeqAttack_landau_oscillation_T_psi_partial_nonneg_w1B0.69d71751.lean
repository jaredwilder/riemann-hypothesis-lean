import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem SeqAttack_landau_oscillation_T_psi_partial_nonneg_w1B0 (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  exact Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)

#print axioms SeqAttack_landau_oscillation_T_psi_partial_nonneg_w1B0
