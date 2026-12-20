import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  refine le_trans (add_le_add_right hHK _) (add_le_add_left ?_ _)
  exact mul_le_mul' (Real.exp_le_exp.mpr hHK) (Real.log_le_log (by linarith) hHK)

#print axioms check_me
