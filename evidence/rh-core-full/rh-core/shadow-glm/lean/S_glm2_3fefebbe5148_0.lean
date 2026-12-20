import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (T : ℝ) (hT : 2 * Real.pi ≤ T) : 0 ≤ T * Real.log (T / (2 * Real.pi)) := by
  exact SeqAttack_landau_oscillation_T_w0L7_zero_count_main_pos_twopi_0 T hT

#print axioms check_me
