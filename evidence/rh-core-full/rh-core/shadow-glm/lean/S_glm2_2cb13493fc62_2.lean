import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  have h := SeqAttack_landau_oscillation_T_w0L1_psi_partial_nonneg_0 (⌊x⌋₊ + 1)
  exact h

#print axioms check_me
