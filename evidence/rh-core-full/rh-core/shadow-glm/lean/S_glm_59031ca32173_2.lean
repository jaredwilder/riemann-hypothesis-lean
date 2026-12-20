import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  have h1 : 0 ≤ 1 + Real.cos t := SeqAttack_landau_oscillation_T_w0L11_fejer_kernel_nonneg_0 t
  have h2 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  exact mg_weil_weighted_two_a36a9f3760 (1 + Real.cos t) (1 - Real.cos t) a b h1 h2

#print axioms check_me
