import Mathlib

theorem mg_h0_abs_im_nonneg_841c36de46 (z : ℂ) : 0 ≤ |z.im| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
