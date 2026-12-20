import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  linarith

#print axioms check_me
