import Mathlib

set_option autoImplicit false

theorem msl_rh_degrading_reach_104 (err0 k tol : Real) (hk : 1 ≤ k) (he : 0 < err0) (hbad : tol < err0) (n : Nat) : tol < err0 * k ^ n := by
  have h1 : (1:Real) ≤ k ^ n := one_le_pow₀ hk
  nlinarith [he, hbad, h1]
