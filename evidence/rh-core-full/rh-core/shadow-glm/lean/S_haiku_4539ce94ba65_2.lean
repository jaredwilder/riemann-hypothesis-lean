import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hH0 : (0:ℝ) < H := by linarith
  have hK0 : (0:ℝ) < K := by linarith
  nlinarith [Real.exp_le_exp.mpr hHK, Real.log_le_log hH0 hHK, Real.log_nonneg hH, Real.exp_pos K, Real.exp_pos H]

#print axioms check_me
