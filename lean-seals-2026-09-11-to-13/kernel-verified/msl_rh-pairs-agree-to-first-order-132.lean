import Mathlib

set_option autoImplicit false

theorem msl_rh_pairs_agree_to_first_order_132 (a s : Real) : ((a+s) + (a-s) = 2*a) ∧ ((a+s)*(a-s) = a^2 - s^2) ∧ (a^2 + s^2 - (a^2 - s^2) = 2*s^2) := by
  refine ⟨by ring, by ring, by ring⟩
