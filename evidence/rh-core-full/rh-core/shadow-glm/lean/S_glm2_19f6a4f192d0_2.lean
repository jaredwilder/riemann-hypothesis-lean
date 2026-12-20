import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  have : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  linarith [mul_nonneg hT this]

#print axioms check_me
