import Mathlib

set_option autoImplicit false

theorem msl_rh_row_as_monotonicity_055 (rk rk1 k : Real) (hk : 1 <= k) (hrk : 0 < rk) (hrk1 : 0 < rk1) : rk * (2*k - 1) <= rk1 * (2*k + 1) <-> rk * (2*k - 1) * 1 <= rk1 * (2*k + 1) * 1 := by
  constructor <;> intro h <;> linarith
