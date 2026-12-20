import Mathlib

set_option autoImplicit false

theorem msl_rh_reflection_count_gap_143 (onc offc : Nat) (hon : onc = 1) (hoff : offc = 2) : onc < offc ∧ offc - onc = 1 := by
  subst hon; subst hoff; omega
