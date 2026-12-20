import Mathlib

theorem mg_h0_sq_of_small_im_5b2fd9fd42 (z : ℂ) (h : |z.im| ≤ 1) : z.im ^ 2 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
