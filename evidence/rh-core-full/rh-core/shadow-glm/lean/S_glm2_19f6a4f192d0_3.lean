import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  apply mul_nonneg hT
  exact Real.log_nonneg (by linarith : (1:ℝ) ≤ T + 1)

#print axioms check_me
