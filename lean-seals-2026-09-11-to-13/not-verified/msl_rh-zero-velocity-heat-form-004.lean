import Mathlib

set_option autoImplicit false

theorem msl_rh_zero_velocity_heat_form_004 (dtH dxH dxxH v : Real) (hne : dxH ≠ 0) (hheat : dtH = -dxxH) (hchain : dtH + dxH * v = 0) : v = dxxH / dxH := by
  subst hheat
  rw [eq_div_iff hne]
  ring_nf at hchain ⊢
  linarith
