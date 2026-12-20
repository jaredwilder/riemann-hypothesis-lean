import Mathlib

theorem mg_sqA_conj_neg_im_1893535bd9 (z : ℂ) : (starRingEnd ℂ (-z)).im ^ 1 = z.im ^ 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
