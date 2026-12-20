import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le)

#print axioms check_me
