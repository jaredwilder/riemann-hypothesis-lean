import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  have h : (1 : ℝ) ≤ T + 1 := by linarith
  exact mul_nonneg hT (Real.log_nonneg h)

#print axioms check_me
