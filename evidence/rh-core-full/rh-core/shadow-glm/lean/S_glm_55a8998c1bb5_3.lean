import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h : 0 ≤ (a + b) ^ 2 - 4 * (a * b) := by ring_nf; nlinarith [sq_nonneg (a - b)]
  have h2 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  nlinarith [sq_nonneg (a - b)]

#print axioms check_me
