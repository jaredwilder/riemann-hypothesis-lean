import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  have h1 : 0 ≤ 1 + Real.cos t := SeqAttack_landau_oscillation_T_w0L11_fejer_kernel_nonneg_0 t
  have h2 : 0 ≤ 1 - Real.cos t := by
    have hcos := Real.cos_le_one t
    linarith
  have h3 : 0 ≤ a ^ 2 := by positivity
  have h4 : 0 ≤ b ^ 2 := by positivity
  have h5 : 0 ≤ (1 + Real.cos t) * a ^ 2 := by positivity
  have h6 : 0 ≤ (1 - Real.cos t) * b ^ 2 := by positivity
  nlinarith [h5, h6]

#print axioms check_me
