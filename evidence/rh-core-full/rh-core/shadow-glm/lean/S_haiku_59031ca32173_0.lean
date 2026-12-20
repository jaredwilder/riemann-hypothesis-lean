import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  have h1 : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  have h2 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have h3 : 0 ≤ a ^ 2 * (1 + Real.cos t) := mul_nonneg (sq_nonneg a) h1
  have h4 : 0 ≤ b ^ 2 * (1 - Real.cos t) := mul_nonneg (sq_nonneg b) h2
  linarith

#print axioms check_me
