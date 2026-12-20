import Mathlib

set_option autoImplicit false

theorem msl_rh_involution_many_orbits_148 (n k m : Nat) (hk : 0 < k) (hcover : n ≤ k * m) : n / k ≤ m := by
  exact Nat.div_le_of_le_mul hcover
