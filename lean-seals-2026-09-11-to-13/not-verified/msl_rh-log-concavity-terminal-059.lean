import Mathlib

set_option autoImplicit false

theorem msl_rh_log_concavity_terminal_059 (Ia Ib Ic Ga Gb Gc : Real) (hGa : 0 < Ga) (hGb : 0 < Gb) (hGc : 0 < Gc) (hIa : 0 < Ia) (hIb : 0 < Ib) (hIc : 0 < Ic) (hG : Ga * Gc = Gb * Gb) : (Ia / Ga) * (Ic / Gc) <= (Ib / Gb) ^ 2 <-> Ia * Ic <= Ib * Ib := by
  have h1 : (Ia / Ga) * (Ic / Gc) = (Ia * Ic) / (Ga * Gc) := by field_simp
  have h2 : (Ib / Gb) ^ 2 = (Ib * Ib) / (Gb * Gb) := by field_simp; ring
  rw [h1, h2, hG]
  constructor <;> intro h <;>
    [ (have := (div_le_div_iff_of_pos_right (by positivity : (0:Real) < Gb * Gb)).mp h; linarith) ;
      (exact (div_le_div_iff_of_pos_right (by positivity : (0:Real) < Gb * Gb)).mpr h) ]
