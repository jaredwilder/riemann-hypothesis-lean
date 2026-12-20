import Mathlib

set_option autoImplicit false

theorem msl_rh_edge_integral_is_square_172b (b : ℝ) : (∫ a in (1/2 : ℝ)..b, (b - a)) = (b - 1/2)^2 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
  ring
