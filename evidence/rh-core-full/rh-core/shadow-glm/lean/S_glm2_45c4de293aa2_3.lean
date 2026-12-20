import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h := SeqAttack_landau_oscillation_T_w0L18_cos_sq_le_one_0 t
  have h2 := SeqAttack_landau_oscillation_T_w0L15_sin_sq_nonneg_gap_0 t
  have h3 := SeqAttack_landau_oscillation_T_w0L13_pyth_sin_cos_0 t
  linarith

#print axioms check_me
