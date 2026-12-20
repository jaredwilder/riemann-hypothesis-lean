import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  exact SeqAttack_landau_oscillation_T_w0L15_lag_rhs_ge_one_0 H hH

#print axioms check_me
