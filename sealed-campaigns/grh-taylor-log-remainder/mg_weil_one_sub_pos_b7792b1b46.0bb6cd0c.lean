import Mathlib

theorem mg_weil_one_sub_pos_b7792b1b46 (x : ℝ) (hx : |x| < 1) : 0 < 1 - |x| := by
  exact sub_pos.mpr hx
