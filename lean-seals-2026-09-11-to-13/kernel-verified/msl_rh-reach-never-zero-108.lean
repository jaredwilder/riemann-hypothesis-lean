import Mathlib

set_option autoImplicit false

theorem msl_rh_reach_never_zero_108 (c : Real) (hc : 0 < c) (n : Nat) (hn : 0 < n) (d : Real) (hd : d * (n:Real) = c) : 0 < d := by
  have hnpos : (0:Real) < (n:Real) := by exact_mod_cast hn
  nlinarith [hd, hc, hnpos]
