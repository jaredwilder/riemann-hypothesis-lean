import Mathlib

set_option autoImplicit false

theorem msl_rh_linear_spread_two_sided_115 (S : Real → Real) (c S0 a b t : Real) (hS : ∀ x : Real, S x = S0 + c * x) (hc : 0 < c) (hab : a ≤ b) (hta : a ≤ t) (htb : t ≤ b) : S a ≤ S t ∧ S t ≤ S b := by
  rw [hS, hS, hS]
  constructor
  · nlinarith [hc, hta]
  · nlinarith [hc, htb]
