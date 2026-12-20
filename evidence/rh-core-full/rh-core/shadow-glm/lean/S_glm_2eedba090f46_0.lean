import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  exact fun t => SeqAttack_landau_oscillation_T_w0L12_fejer_double_nonneg_0 t

#print axioms check_me
