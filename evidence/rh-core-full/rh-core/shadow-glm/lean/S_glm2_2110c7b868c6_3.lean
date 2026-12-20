import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H K : ℝ) (hH : 1 ≤ H) (hHK : H ≤ K) : H + Real.exp H * Real.log H ≤ K + Real.exp K * Real.log K := by
  have hK : 1 ≤ K := le_trans hH hHK
  have h1 : Real.log H ≤ Real.log K := Real.log_le_log (by linarith) hHK
  have h2 : Real.exp H ≤ Real.exp K := Real.exp_le_exp.mpr hHK
  have h3 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h4 : 0 ≤ Real.exp H := (Real.exp_pos H).le
  nlinarith [h1, h2, h3, h4]

#print axioms check_me
