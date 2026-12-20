import Mathlib

set_option autoImplicit false

theorem msl_rh_factored_witness_carries_only_own_131 (own1 own2 K : Real) (hK : K ≠ 0) (heq : own1 * K = own2 * K) : own1 = own2 := by
  exact mul_right_cancel₀ hK heq
