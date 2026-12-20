import Mathlib

theorem mg_h0_im_zero_case_4564a9d097 (z : ℂ) (h : z.im = 0) : z.im ^ 1 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
