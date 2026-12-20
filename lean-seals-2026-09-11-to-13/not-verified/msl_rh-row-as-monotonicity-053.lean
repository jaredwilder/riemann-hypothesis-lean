import Mathlib

set_option autoImplicit false

theorem msl_rh_row_as_monotonicity_053 (A B p q : Real) (hp : 0 < p) (hq : 0 < q) : (A * q <= B * p) <-> (A / p <= B / q) := by
  constructor <;> intro h
  · have h1 : A / p * (p * q) = A * q := by field_simp; ring
    have h2 : B / q * (p * q) = B * p := by field_simp; ring
    have hpq : 0 < p * q := mul_pos hp hq
    nlinarith [h, h1, h2, hpq, mul_le_mul_of_nonneg_right (le_refl (A/p)) (le_of_lt hpq)]
  · have hpq : 0 < p * q := mul_pos hp hq
    have := mul_le_mul_of_nonneg_right h (le_of_lt hpq)
    field_simp at this
    nlinarith [this]
