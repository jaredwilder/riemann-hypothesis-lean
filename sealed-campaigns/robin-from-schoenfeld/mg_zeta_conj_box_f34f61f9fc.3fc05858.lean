import Mathlib

theorem mg_zeta_conj_box_f34f61f9fc (s : ℂ) (hs : 1 < s.re) : riemannZeta (starRingEnd ℂ s) ≠ 0 := by
  exact riemannZeta_ne_zero_of_one_lt_re hs
