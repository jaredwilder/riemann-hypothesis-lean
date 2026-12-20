import Mathlib

set_option autoImplicit false

theorem msl_rh_tilt_reversal_058 (a b : Real) (ha : 0 < a) (hb : 0 < b) : a * b <= ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]
