import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem check_me (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos θ + 1)]

#print axioms check_me
