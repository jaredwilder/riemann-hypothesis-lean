import Mathlib

theorem mg_node_H0STRIP_sqA_conj_neg_im_1141e16254 (z : ℂ) : (starRingEnd ℂ (-z)).im ^ 2 = z.im ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
