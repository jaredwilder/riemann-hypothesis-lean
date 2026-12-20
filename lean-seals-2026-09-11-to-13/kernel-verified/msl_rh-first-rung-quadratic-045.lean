import Mathlib

set_option autoImplicit false

theorem msl_rh_first_rung_quadratic_045 (A0 A2 A4 B0 B2 B4 c : Real) : (A0 - c*B0) * (A4 - c*B4) <= 3 * (A2 - c*B2)^2 <-> 0 <= (3*B2^2 - B0*B4)*c^2 + (-6*A2*B2 + A0*B4 + A4*B0)*c + (3*A2^2 - A0*A4) := by
  constructor <;> intro h <;> nlinarith [h, sq_nonneg (A2 - c*B2)]
