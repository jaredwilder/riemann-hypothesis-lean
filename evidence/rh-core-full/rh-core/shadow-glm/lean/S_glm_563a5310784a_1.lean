import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  have h := SeqAttack_landau_oscillation_T_w0L1_lag_rhs_nonneg_factor_0 H hH
  linarith

#print axioms check_me
