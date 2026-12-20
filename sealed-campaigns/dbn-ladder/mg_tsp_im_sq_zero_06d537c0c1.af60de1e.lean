import Mathlib

theorem mg_tsp_im_sq_zero_06d537c0c1 (z : ℂ) (h : z.im ^ 2 = 0) : z.im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
