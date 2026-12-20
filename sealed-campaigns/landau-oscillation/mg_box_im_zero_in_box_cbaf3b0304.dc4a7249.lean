import Mathlib

theorem mg_box_im_zero_in_box_cbaf3b0304 (s : ℂ) (h : s.im = 0) : |s.im| ≤ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
