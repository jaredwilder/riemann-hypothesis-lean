import Mathlib

set_option autoImplicit false

theorem msl_rh_second_moment_height_blind_162 (d t : ℝ) : ((1/2+d)^2 - t^2) * 2 + ((1/2-d)^2 - t^2) * 2 - (((1/2:ℝ)^2 - t^2) * 4) = 4 * d^2 := by ring
