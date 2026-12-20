import Mathlib

set_option autoImplicit false

theorem msl_rh_moment_log_convexity_atom_074 (A B u1 u2 : Real) (hA : 0 < A) (hB : 0 < B) : (A * u1 ^ 2 + B * u2 ^ 2) * (A + B) ≥ (A * u1 + B * u2) ^ 2 := by
  nlinarith [mul_pos hA hB, sq_nonneg (u1 - u2), mul_nonneg (le_of_lt (mul_pos hA hB)) (sq_nonneg (u1 - u2))]
