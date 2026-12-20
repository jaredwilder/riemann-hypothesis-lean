import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  exact SeqAttack_landau_oscillation_T_w0L1_psi_partial_nonneg_0 (⌊x⌋₊ + 1)

#print axioms check_me
