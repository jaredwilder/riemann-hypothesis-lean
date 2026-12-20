import Mathlib

set_option autoImplicit false

theorem msl_rh_unimodality_logderiv_antitone_046 (j : Nat) (a c x y : Real) (ha : 0 < a) (hx : 0 < x) (hxy : x < y) : (j:Real)/y + c - a * Real.exp y < (j:Real)/x + c - a * Real.exp x := by
  have h1 : (j:Real)/y <= (j:Real)/x := by
    apply div_le_div_of_nonneg_left (by positivity) hx hxy.le
  have h2 : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  nlinarith [h1, h2, ha, hx]
