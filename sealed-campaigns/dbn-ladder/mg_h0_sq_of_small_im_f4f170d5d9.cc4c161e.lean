import Mathlib

theorem mg_h0_sq_of_small_im_f4f170d5d9 (z : ℂ) (h : |z.im| ≤ 1) : z.im ^ 1 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
