import Mathlib

set_option autoImplicit false

theorem msl_rh_corner_three_term_070 (a0 a1 a2 : Real) (h0 : 0 < a0) (hD2 : 0 < a1 * a1 - a0 * a2) : (1 * (a1 * a1) < (1 + 1) * (a1 * a1 - a0 * a2)) <-> (2 * (a0 * a2) < a1 * a1) := by
  constructor <;> intro h <;> nlinarith [h]
