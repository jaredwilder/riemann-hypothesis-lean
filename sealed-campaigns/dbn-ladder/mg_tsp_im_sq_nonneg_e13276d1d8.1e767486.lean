import Mathlib

theorem mg_tsp_im_sq_nonneg_e13276d1d8 (z : ℂ) : 0 ≤ z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
