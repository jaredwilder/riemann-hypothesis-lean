import Mathlib

theorem mg_node_H0STRIP_sqA_neg_im_b27414e3b9 (z : ℂ) : (-z).im = -z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
