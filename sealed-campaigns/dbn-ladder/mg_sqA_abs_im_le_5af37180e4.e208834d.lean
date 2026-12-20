import Mathlib

theorem mg_sqA_abs_im_le_5af37180e4 (z : ℂ) (h : z.im ^ 2 ≤ 1) : |z.im| ≤ 1 := by
  exact (sq_le_one_iff_abs_le_one z.im).mp h
