import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : -(a ^ 2 + b ^ 2) ≤ 2 * a * b := by
  have h := sq_nonneg (a + b)
  nlinarith [h]

#print axioms check_me
