import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) (hx : 0 ≤ x) : (0 : ℝ) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
  exact SeqAttack_landau_oscillation_T_w0L2_psi_sum_nonneg_floor_0 x hx

#print axioms check_me
