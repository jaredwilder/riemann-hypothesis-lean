import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  exact SeqAttack_landau_oscillation_T_w0L14_lag_rhs_mono_in_H_0 H K hH hHK

#print axioms check_me
