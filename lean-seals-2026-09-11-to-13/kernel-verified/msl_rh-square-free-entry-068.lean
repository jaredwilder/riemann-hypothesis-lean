import Mathlib

set_option autoImplicit false

theorem msl_rh_square_free_entry_068 (P S C r k : Real) (hDJ : C = P + S) : (k + r) * P <= k * C <-> r * P <= k * S := by
  subst hDJ
  constructor <;> intro h <;> nlinarith [h]
