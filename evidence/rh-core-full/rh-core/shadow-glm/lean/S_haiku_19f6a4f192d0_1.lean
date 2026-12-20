import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  apply mul_nonneg hT
  apply Real.log_nonneg
  linarith

#print axioms check_me
