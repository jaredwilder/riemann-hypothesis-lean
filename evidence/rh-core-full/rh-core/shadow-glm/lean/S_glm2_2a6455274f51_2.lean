import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have h : 0 ≤ Real.log (3 / 2 : ℝ) := mg_log_nonneg_of_one_le_b03028ecee (3 / 2 : ℝ) le_rfl
  have hp : 0 ≤ Real.exp (3 / 2 : ℝ) := le_of_lt (Real.exp_pos (3 / 2 : ℝ))
  nlinarith [hp, h]

#print axioms check_me
