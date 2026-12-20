import Mathlib

set_option autoImplicit false

theorem msl_rh_local_ceiling_suffices_114d (B d : Real) (hB : 0 < B) (hd : 0 < d) (hterm : 1/(d*d) ≤ B) : 1 ≤ B * (d*d) := by
  have hdd : 0 < d*d := mul_pos hd hd
  rw [div_le_iff₀ hdd] at hterm
  linarith
