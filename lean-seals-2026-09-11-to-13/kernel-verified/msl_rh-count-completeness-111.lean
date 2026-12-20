import Mathlib

set_option autoImplicit false

theorem msl_rh_count_completeness_111 (c n N : Nat) (hle : c ≤ n) (htot : n ≤ N) (heq : c = N) : c = n ∧ n = N := by
  omega
