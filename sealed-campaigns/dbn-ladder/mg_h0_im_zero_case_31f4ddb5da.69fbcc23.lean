import Mathlib

theorem mg_h0_im_zero_case_31f4ddb5da (z : ℂ) (h : z.im = 0) : z.im ^ 4 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
