import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have h1 : Real.log H ≤ Real.log K := Real.log_le_log (by linarith) hHK
  have h2 : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have h0 : 0 ≤ Real.log H := Real.log_nonneg hH
  have hK : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  nlinarith [Real.exp_pos H, Real.exp_pos K, mul_nonneg (Real.exp_pos K).le (sub_nonneg.mpr h1), mul_nonneg (sub_nonneg.mpr h2) hK]

#print axioms check_me
