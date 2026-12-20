import Mathlib

set_option autoImplicit false

theorem msl_rh_dual_scale_tension_096 (a b A B : Real) (hdual : a * b = 1) (ha : A ≤ a) (hb : B ≤ b) (hApos : 0 < A) (hBpos : 0 < B) : A * B ≤ 1 := by
  nlinarith [mul_pos hApos hBpos, hApos, hBpos]
