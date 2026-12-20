import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hH0 : (0:ℝ) < H := by linarith
  have h1 : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have h2 : Real.log H ≤ Real.log K := Real.log_le_log hH0 hHK
  have h3 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h4 : Real.exp H * Real.log H ≤ Real.exp K * Real.log K := mul_le_mul h1 h2 h3 (Real.exp_pos K).le
  linarith

#print axioms check_me
