import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (n : ℕ) : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  exact fun n => SeqAttack_landau_oscillation_T_w0L1_psi_partial_nonneg_0 n

#print axioms check_me
