import Mathlib

set_option autoImplicit false

theorem msl_rh_two_directions_cannot_both_hold_113 (f : Real → Real) (a b : Real) (hab : a < b) (hup : f a < f b) (hdn : f b < f a) : False := by
  exact absurd hup (not_lt.mpr (le_of_lt hdn))
