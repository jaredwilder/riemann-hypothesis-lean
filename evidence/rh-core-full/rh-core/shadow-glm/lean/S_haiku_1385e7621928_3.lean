import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (x : ℝ) : 0 ≤ x ^ 2 - 2 * x + 1 := by
  have h := sq_nonneg (x - 1); ring_nf at h ⊢; linarith

#print axioms check_me
