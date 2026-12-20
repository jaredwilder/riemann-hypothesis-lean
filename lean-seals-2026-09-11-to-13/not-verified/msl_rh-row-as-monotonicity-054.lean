import Mathlib

set_option autoImplicit false

theorem msl_rh_row_as_monotonicity_054 (A B p q : Real) (hp : 0 < p) (hq : 0 < q) : (A * q <= B * p) <-> (A / p <= B / q) := by
  rw [div_le_div_iff hp hq]
  constructor <;> intro h <;> nlinarith [h]
