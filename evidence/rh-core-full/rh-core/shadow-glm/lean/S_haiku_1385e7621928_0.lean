import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ x ^ 2 - 2 * x + 1 := by
  nlinarith [sq_nonneg (x - 1)]

#print axioms check_me
