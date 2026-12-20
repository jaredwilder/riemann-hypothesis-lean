import Mathlib

theorem r1_zero_free_re_gt_one (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re hs
#print axioms r1_zero_free_re_gt_one
