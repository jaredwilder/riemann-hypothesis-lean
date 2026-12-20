import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h := SeqAttack_landau_oscillation_T_w0L11_fejer_kernel_nonneg_0 t
  linarith [h]

#print axioms check_me
