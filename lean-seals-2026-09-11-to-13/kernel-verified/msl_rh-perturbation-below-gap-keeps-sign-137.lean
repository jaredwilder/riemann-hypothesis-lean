import Mathlib

set_option autoImplicit false

theorem msl_rh_perturbation_below_gap_keeps_sign_137 (v e : Real) (hv : 0 < v) (he : |e| < v) : 0 < v + e := by
  have h := abs_lt.mp he
  linarith [h.1]
