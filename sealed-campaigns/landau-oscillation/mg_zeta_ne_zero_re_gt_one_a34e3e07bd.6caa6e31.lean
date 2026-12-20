import Mathlib

theorem mg_zeta_ne_zero_re_gt_one_a34e3e07bd  : ∀ s : ℂ, 1 < s.re → riemannZeta s ≠ 0 := by
  (expose_names; exact riemannZeta_ne_zero_of_one_lt_re h)
