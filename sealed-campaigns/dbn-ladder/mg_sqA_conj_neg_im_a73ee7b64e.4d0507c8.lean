import Mathlib

theorem mg_sqA_conj_neg_im_a73ee7b64e (z : ℂ) : (starRingEnd ℂ (-z)).im ^ 4 = z.im ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
