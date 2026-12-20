import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  exact SeqAttack_landau_oscillation_T_w0L19_weighted_fejer_sq_0 a b t

#print axioms check_me
