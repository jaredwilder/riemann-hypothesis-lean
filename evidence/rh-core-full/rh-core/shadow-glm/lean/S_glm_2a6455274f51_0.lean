import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  exact SeqAttack_landau_oscillation_T_w0L16_lag_rhs_at_3_2_floor_0

#print axioms check_me
