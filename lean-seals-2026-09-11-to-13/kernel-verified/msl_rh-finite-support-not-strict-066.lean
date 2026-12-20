import Mathlib

set_option autoImplicit false

theorem msl_rh_finite_support_not_strict_066 (x y : Real) (hA : x = 0) (hB : y = 0) : x * y - x * y = 0 ∧ x * x - y * y = 0 := by
  subst hA; subst hB
  constructor <;> ring
