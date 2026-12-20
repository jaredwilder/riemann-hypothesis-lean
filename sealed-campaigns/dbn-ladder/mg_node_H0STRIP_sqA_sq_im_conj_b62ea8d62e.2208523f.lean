import Mathlib

theorem mg_node_H0STRIP_sqA_sq_im_conj_b62ea8d62e (z : ℂ) : (starRingEnd ℂ z).im ^ 2 = z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
