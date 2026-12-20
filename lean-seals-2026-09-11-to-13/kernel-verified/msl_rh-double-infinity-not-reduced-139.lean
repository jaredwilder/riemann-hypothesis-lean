import Mathlib

set_option autoImplicit false

theorem msl_rh_double_infinity_not_reduced_139 (Q : Nat → Nat → Prop) (N : Nat) (hout : ∀ i : Nat, i ≤ N → ∀ j : Nat, Q i j) (i0 : Nat) (hi0 : i0 ≤ N) (j0 : Nat) : Q i0 j0 := by
  exact hout i0 hi0 j0
