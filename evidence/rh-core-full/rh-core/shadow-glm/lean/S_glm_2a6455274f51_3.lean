import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : (3 / 2 : ℝ) ≤ 3 / 2 + Real.exp (3 / 2) * Real.log (3 / 2) := by
  have h2 : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := r6_log_32
  have he : (0 : ℝ) ≤ Real.exp (3 / 2) := le_of_lt (Real.exp_pos (3 / 2))
  have := mul_nonneg he (le_trans (by norm_num : (0:ℝ) ≤ 2/5) h2)
  linarith

#print axioms check_me
