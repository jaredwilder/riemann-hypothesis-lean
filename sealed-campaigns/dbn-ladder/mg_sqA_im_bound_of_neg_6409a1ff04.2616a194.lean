import Mathlib

theorem mg_sqA_im_bound_of_neg_6409a1ff04 (z : ℂ) (h : (-z).im ^ 2 ≤ 1) : z.im ^ 2 ≤ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
