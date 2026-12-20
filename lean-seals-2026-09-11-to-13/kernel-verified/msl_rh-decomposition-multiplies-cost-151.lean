import Mathlib

set_option autoImplicit false

theorem msl_rh_decomposition_multiplies_cost_151 (c : Nat) (M : Nat) (hc : 0 < c) (hM : 1 ≤ M) : c ≤ M * c := by
  calc c = 1 * c := by ring
    _ ≤ M * c := Nat.mul_le_mul_right c hM
