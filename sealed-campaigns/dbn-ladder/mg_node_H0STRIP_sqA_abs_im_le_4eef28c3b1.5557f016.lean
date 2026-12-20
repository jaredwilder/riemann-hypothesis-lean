import Mathlib

theorem mg_node_H0STRIP_sqA_abs_im_le_4eef28c3b1 (z : ℂ) (h : z.im ^ 2 ≤ 1) : |z.im| ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
