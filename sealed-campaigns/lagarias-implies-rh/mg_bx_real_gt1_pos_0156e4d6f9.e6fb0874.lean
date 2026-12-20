import Mathlib

theorem mg_bx_real_gt1_pos_0156e4d6f9 (s : ℝ) (hs : 1 < s) : 0 < (riemannZeta (s:ℂ)).re := by
  exact riemannZeta_re_pos_of_one_lt hs
