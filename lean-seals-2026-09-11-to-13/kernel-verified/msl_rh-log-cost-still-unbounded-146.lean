import Mathlib

set_option autoImplicit false

theorem msl_rh_log_cost_still_unbounded_146 (c B x : Real) (hc : 0 < c) (hx : Real.exp (B/c) < x) (hxp : 0 < x) : B < c * Real.log x := by
  have h1 : B/c < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos (B/c)) hx
    rwa [Real.log_exp] at this
  rw [div_lt_iff₀ hc] at h1
  linarith
