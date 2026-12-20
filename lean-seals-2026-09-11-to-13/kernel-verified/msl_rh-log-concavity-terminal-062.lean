import Mathlib

set_option autoImplicit false

theorem msl_rh_log_concavity_terminal_062 (Ia Ib Ic Ga Gb Gc : Real) (hGa : 0 < Ga) (hGc : 0 < Gc) (hG : Ga * Gc = Gb * Gb) : (Ia * Ic) * (Gb * Gb) <= (Ib * Ib) * (Ga * Gc) <-> Ia * Ic <= Ib * Ib := by
  rw [hG]
  have hp : (0:Real) < Gb * Gb := by
    nlinarith [mul_pos hGa hGc, hG]
  constructor <;> intro h <;> nlinarith [h, hp]
