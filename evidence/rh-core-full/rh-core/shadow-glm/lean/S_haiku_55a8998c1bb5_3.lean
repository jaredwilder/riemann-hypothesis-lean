import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]

#print axioms check_me
