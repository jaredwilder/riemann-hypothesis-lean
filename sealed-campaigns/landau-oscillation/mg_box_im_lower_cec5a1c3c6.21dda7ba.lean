import Mathlib

theorem mg_box_im_lower_cec5a1c3c6 (T : ℝ) (s : ℂ) (h : |s.im| ≤ T) : -T ≤ s.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
