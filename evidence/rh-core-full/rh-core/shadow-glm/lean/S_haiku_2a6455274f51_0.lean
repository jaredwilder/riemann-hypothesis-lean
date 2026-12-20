import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have h1 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.exp (3 / 2) := Real.exp_pos _
  have h3 := mul_pos h2 h1
  linarith

#print axioms check_me
