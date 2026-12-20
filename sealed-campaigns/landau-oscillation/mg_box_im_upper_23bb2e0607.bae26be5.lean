import Mathlib

theorem mg_box_im_upper_23bb2e0607 (T : ℝ) (s : ℂ) (h : |s.im| ≤ T) : s.im ≤ T := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
