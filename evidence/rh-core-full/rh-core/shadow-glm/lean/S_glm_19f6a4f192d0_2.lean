import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 0 ≤ T) : 0 ≤ T * Real.log (T + 1) := by
  have h1 : (1 : ℝ) ≤ T + 1 := by omega
  have h2 : 0 ≤ Real.log (T + 1) := Real.log_nonneg h1
  exact mul_nonneg hT h2

#print axioms check_me
