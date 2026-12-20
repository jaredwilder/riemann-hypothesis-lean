import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : -(a ^ 2 + b ^ 2) ≤ 2 * a * b := by
  have h1 : 0 ≤ a ^ 2 := sq_nonneg a
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  have h3 : 0 ≤ (a + b) ^ 2 := sq_nonneg (a + b)
  have h4 : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  linarith

#print axioms check_me
