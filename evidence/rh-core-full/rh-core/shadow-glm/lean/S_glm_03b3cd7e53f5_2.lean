import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b : ℝ) : -(a ^ 2 + b ^ 2) ≤ 2 * a * b := by
  exact SeqAttack_landau_oscillation_T_w0L3_weil_cross_bound_neg_0 a b

#print axioms check_me
