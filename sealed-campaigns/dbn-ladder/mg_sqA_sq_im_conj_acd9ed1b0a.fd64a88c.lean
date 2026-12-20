import Mathlib

theorem mg_sqA_sq_im_conj_acd9ed1b0a (z : ℂ) : (starRingEnd ℂ z).im ^ 2 = z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
