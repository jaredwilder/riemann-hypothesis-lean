import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem SeqAttack_rh_277_poly_T_w0B0  : ∀ x u : ℝ, 0 ≤ x → 0 ≤ u → u ≤ 76729/10000 → 0 < 1377/8 + 647/16*u - 1/2*u^2 - u^3 + x*(1863/4 + 81*u) + x^2*(513 + 109/2*u - 2*u^2) + x^3*(294 + 12*u) + x^4*(90 - u) + 12*x^5 := by
  intro x u hx hu hU
  nlinarith [mul_nonneg hx hu, sq_nonneg x, mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg hu hu, mul_nonneg (sub_nonneg.2 hU) hu, mul_nonneg (sub_nonneg.2 hU) (mul_nonneg hu hu), pow_nonneg hx 4, pow_nonneg hx 5]

#print axioms SeqAttack_rh_277_poly_T_w0B0
