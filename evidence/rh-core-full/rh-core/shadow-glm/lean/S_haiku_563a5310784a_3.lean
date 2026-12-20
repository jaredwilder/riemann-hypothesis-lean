import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (H : ℝ) (hH : 1 ≤ H) : 1 ≤ H + Real.exp H * Real.log H := by
  nlinarith [mul_nonneg (Real.exp_pos H).le (Real.log_nonneg hH)]

#print axioms check_me
