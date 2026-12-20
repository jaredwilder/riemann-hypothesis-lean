import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h := SeqAttack_landau_oscillation_T_w0L19_weighted_fejer_sq_0 1 0 t
  have h2 := SeqAttack_landau_oscillation_T_w0L13_pyth_sin_cos_0 t
  have h3 := SeqAttack_landau_oscillation_T_w0L14_cos_double_identity_0 t
  linarith

#print axioms check_me
