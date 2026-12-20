import Mathlib

theorem mg_node_H0STRIP_sqA_im_sq_even_pa_8834898eb8 (z : ℂ) (h : z.im ^ 2 ≤ 1) : (-z).im ^ 2 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
