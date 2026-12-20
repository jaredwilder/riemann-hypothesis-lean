import Mathlib

theorem mg_tsp_conj_im_835d9316c6 (z : ℂ) : ((starRingEnd ℂ) z).im = -z.im := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
