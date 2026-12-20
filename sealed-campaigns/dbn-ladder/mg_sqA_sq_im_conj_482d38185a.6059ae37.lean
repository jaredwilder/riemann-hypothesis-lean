import Mathlib

theorem mg_sqA_sq_im_conj_482d38185a (z : ℂ) : (starRingEnd ℂ z).im ^ 4 = z.im ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
