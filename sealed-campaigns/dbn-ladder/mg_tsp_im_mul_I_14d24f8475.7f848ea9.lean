import Mathlib

theorem mg_tsp_im_mul_I_14d24f8475 (z : ℂ) : (z * Complex.I).im = z.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
