import Mathlib

set_option autoImplicit false

theorem msl_rh_symmetrization_integrand_041 (x y : Real) (m : Nat) : x^m * y^m * (y^2 - x^2)^2 = x^m * y^(m+4) + x^(m+4) * y^m - 2 * (x^(m+2) * y^(m+2)) := by
  have h : (y^2 - x^2)^2 = y^4 - 2*(x^2*y^2) + x^4 := by ring
  rw [h]
  ring
