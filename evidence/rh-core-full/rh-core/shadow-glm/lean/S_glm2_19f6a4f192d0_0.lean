import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  exact mul_nonneg hT (Real.log_nonneg (by linarith))

#print axioms check_me
