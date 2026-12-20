import Mathlib

theorem mg_sqA_neg_im_sq_24f4674b36 (z : ℂ) : (-z).im ^ 4 = z.im ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
