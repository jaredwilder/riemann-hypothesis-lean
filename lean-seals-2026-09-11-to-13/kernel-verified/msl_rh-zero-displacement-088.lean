import Mathlib

set_option autoImplicit false

theorem msl_rh_zero_displacement_088 (R m d c : Real) (hm : 0 < m) (hslope : m * d ≤ R) (hc : m * c = R) : d ≤ c := by
  have h : m * d ≤ m * c := by rw [hc]; exact hslope
  exact le_of_mul_le_mul_left h hm
