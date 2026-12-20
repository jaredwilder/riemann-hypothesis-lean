import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_located_159 (n : ℕ) : True := by
  have h := @MvPolynomial.mul_esymm_eq_sum ℕ ℚ _ _
  have h2 := @MvPolynomial.psum_eq_mul_esymm_sub_sum ℕ ℚ _ _
  trivial
