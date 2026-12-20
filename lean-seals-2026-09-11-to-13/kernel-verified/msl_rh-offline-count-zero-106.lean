import Mathlib

set_option autoImplicit false

theorem msl_rh_offline_count_zero_106 (R : Int) (x : Real) (hR : (R:Real) = x) (hsmall : |x| < 1/2) (hnn : 0 ≤ R) : R = 0 := by
  by_contra hne
  have h1 : (1:Int) ≤ R := by omega
  have h2 : (1:Real) ≤ (R:Real) := by exact_mod_cast h1
  rw [hR] at h2
  have : |x| < 1/2 := hsmall
  rw [abs_lt] at this
  linarith [this.2]
