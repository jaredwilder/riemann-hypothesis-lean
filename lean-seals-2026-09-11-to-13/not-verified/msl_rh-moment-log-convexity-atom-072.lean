import Mathlib

set_option autoImplicit false

theorem msl_rh_moment_log_convexity_atom_072 (w1 w2 u1 u2 : Real) (hw1 : 0 < w1) (hw2 : 0 < w2) (hu1 : 0 < u1) (hu2 : 0 < u2) : (w1 * u1 + w2 * u2) * (w1 / u1 + w2 / u2) ≥ (w1 + w2) ^ 2 := by
  have h1 : u1 ≠ 0 := ne_of_gt hu1
  have h2 : u2 ≠ 0 := ne_of_gt hu2
  rw [ge_iff_le, div_add_div _ _ h1 h2, le_div_iff (by positivity)]
  nlinarith [sq_nonneg (u1 - u2), sq_nonneg (w1 * u2 - w2 * u1), mul_pos hw1 hw2, mul_pos hu1 hu2]
