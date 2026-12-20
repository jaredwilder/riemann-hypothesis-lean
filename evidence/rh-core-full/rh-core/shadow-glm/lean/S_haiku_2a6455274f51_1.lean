import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have := mul_pos (Real.exp_pos (3 / 2)) (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2))
  linarith

#print axioms check_me
