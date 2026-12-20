import Mathlib

theorem mg_sqA_neg_im_700e91fd2d (z : ℂ) : (-z).im = -z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
