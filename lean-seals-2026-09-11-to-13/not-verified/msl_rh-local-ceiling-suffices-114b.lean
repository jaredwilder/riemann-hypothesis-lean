import Mathlib

set_option autoImplicit false

theorem msl_rh_local_ceiling_suffices_114b (B d : Real) (hB : 0 < B) (hd : 0 < d) (hterm : 1/(d*d) ≤ B) : 1/Real.sqrt B ≤ d := by
  have hdd : 0 < d*d := mul_pos hd hd
  have h1 : 1 ≤ B * (d*d) := by
    rw [div_le_iff₀ hdd] at hterm; linarith
  have hs : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt (le_of_lt hB)
  have hsp : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  rw [div_le_iff₀ hsp]
  nlinarith [hs, hsp, hd, h1]
