import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ x ^ 2 - 2 * x + 1 := by
  linarith [sq_nonneg (x - 1), show (x - 1) ^ 2 = x ^ 2 - 2 * x + 1 by ring]

#print axioms check_me
