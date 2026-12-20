import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  have h1 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h2 : 0 ≤ Real.exp H * Real.log H := mul_nonneg (Real.exp_pos H).le h1
  linarith

#print axioms check_me
