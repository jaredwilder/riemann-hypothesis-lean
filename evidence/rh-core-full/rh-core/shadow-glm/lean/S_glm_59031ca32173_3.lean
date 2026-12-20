import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  have h1 : 0 ≤ 1 + Real.cos t := SeqAttack_landau_oscillation_T_w0L11_fejer_kernel_nonneg_0 t
  have h2 : 0 ≤ 1 - Real.cos t := by
    have := Real.cos_le_one t
    linarith
  have ha : 0 ≤ a ^ 2 := by nlinarith
  have hb : 0 ≤ b ^ 2 := by nlinarith
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

#print axioms check_me
