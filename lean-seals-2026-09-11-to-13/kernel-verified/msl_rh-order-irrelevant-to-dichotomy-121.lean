import Mathlib

set_option autoImplicit false

theorem msl_rh_order_irrelevant_to_dichotomy_121 (C B x : Real) (hC : 0 < C) (hx : 1 < x) (hlt : B < C * Real.log x) : ¬ (C * Real.log x ≤ B) := by
  exact not_le.mpr hlt
