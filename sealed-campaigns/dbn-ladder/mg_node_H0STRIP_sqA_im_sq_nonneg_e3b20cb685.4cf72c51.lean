import Mathlib

theorem mg_node_H0STRIP_sqA_im_sq_nonneg_e3b20cb685 (z : ℂ) : 0 ≤ z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
