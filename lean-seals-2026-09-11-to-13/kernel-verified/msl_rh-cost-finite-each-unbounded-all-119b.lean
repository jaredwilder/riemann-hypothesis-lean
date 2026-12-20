import Mathlib

set_option autoImplicit false

theorem msl_rh_cost_finite_each_unbounded_all_119b (c B e : Real) (hc : 0 < c) (he : 0 < e) (hlt : B * e^2 < c) : B < c / e^2 := by
  have h2 : (0:Real) < e^2 := by positivity
  rw [lt_div_iff₀ h2]
  linarith
