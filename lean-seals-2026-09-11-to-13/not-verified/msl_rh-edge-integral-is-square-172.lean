import Mathlib

set_option autoImplicit false

theorem msl_rh_edge_integral_is_square_172 (b : ℝ) : (∫ a in (1/2 : ℝ)..b, (b - a)) = (b - 1/2)^2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_id)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_id]
  ring
