import Mathlib

set_option autoImplicit false

theorem msl_rh_log_concavity_terminal_060 (Ia Ib Ic Ga Gb Gc : Real) (hGa : 0 < Ga) (hGb : 0 < Gb) (hGc : 0 < Gc) (hG : Ga * Gc = Gb * Gb) : (Ia / Ga) * (Ic / Gc) <= (Ib / Gb) ^ 2 <-> Ia * Ic <= Ib * Ib := by
  have hp : (0:Real) < Gb * Gb := by positivity
  have h1 : (Ia / Ga) * (Ic / Gc) = (Ia * Ic) / (Gb * Gb) := by
    rw [← hG]; field_simp
  have h2 : (Ib / Gb) ^ 2 = (Ib * Ib) / (Gb * Gb) := by
    field_simp
  rw [h1, h2]
  constructor <;> intro h <;> nlinarith [h, hp, mul_pos hGb hGb]
