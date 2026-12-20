import Mathlib
theorem r5_lagarias_n3_bounds : (4:ℝ) ≤ (11/6:ℝ) + Real.exp (11/6) * Real.log (11/6) := by
  have hq : (1:ℝ) + 11/6 + (11/6)^2/2 ≤ Real.exp (11/6) := Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hl : (1:ℝ) - 1/(11/6) ≤ Real.log (11/6) := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 11/6 by norm_num)
  nlinarith [Real.exp_pos (11/6)]
#print axioms r5_lagarias_n3_bounds
