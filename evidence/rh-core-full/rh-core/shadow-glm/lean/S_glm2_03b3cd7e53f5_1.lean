import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : -(a ^ 2 + b ^ 2) ≤ 2 * a * b := by
  have h : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  have h2 : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
  have h3 : 0 ≤ a ^ 2 + b ^ 2 + 2 * a * b := by linarith [h, h2]
  linarith

#print axioms check_me
