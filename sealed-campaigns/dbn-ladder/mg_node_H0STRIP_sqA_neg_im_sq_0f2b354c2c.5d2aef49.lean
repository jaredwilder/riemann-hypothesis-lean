import Mathlib

theorem mg_node_H0STRIP_sqA_neg_im_sq_0f2b354c2c (z : ℂ) : (-z).im ^ 2 = z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
