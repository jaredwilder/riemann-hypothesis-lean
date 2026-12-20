import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_probe_158 (n : ℕ) : True := by
  have := @MvPolynomial.mul_esymm_eq_sum
  trivial
