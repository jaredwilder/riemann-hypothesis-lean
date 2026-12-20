import Mathlib

set_option autoImplicit false

theorem msl_rh_moment_log_convexity_atom_073 (w1 w2 u1 u2 : Real) (hw1 : 0 < w1) (hw2 : 0 < w2) (hu1 : 0 < u1) (hu2 : 0 < u2) (A B : Real) (hA : A * u1 = w1) (hB : B * u2 = w2) : (w1 * u1 + w2 * u2) * (A + B) ≥ (w1 + w2) ^ 2 := by
  nlinarith [sq_nonneg (w1 * u2 - w2 * u1), mul_pos hu1 hu2, mul_pos hw1 hw2, sq_nonneg (u1 - u2), mul_pos (mul_pos hu1 hu2) (mul_pos hw1 hw2)]
