import Mathlib

theorem mg_zeta_real_axis_gt_one_1bf4db2195  : ∀ x : ℝ, 1 < x → riemannZeta (x : ℂ) ≠ 0 := by
  (expose_names; exact riemannZeta_ne_zero_of_one_lt_re h)
