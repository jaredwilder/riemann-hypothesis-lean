import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  have hc1 := Real.neg_one_le_cos t
  have hc2 := Real.cos_le_one t
  exact add_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg b) (by linarith))

#print axioms check_me
