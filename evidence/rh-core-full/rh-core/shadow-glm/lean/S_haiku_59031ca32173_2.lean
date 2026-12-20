import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  refine add_nonneg (mul_nonneg (sq_nonneg a) ?_) (mul_nonneg (sq_nonneg b) ?_)
  · linarith [Real.neg_one_le_cos t]
  · linarith [Real.cos_le_one t]

#print axioms check_me
