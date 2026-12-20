import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_defect_kernel_rank3_split_d14b  : ∀ (a u v : ℝ), 2 * (Real.cosh (a * (u - v)) - 1) = 2 * Real.cosh (a * u) * Real.cosh (a * v) - 2 * Real.sinh (a * u) * Real.sinh (a * v) - 2 := by
  intro a u v
  rw [show a * (u - v) = a * u - a * v by ring, Real.cosh_sub]
  ring
