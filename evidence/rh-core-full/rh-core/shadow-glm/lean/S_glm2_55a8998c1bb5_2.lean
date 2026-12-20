import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := by ring
  linarith [h, h2]

#print axioms check_me
