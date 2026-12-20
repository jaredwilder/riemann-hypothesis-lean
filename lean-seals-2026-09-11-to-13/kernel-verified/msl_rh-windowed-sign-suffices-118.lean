import Mathlib

set_option autoImplicit false

theorem msl_rh_windowed_sign_suffices_118 (W R : Real) (hR : 0 < R) (hW : W < 0) : W * R < 0 := by
  exact mul_neg_of_neg_of_pos hW hR
