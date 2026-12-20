import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  have h := mg_weil_cross_bound_0444162afd a b
  linarith

#print axioms check_me
