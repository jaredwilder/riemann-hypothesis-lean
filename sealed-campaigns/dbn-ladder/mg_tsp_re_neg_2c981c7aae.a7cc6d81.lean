import Mathlib

theorem mg_tsp_re_neg_2c981c7aae (z : ℂ) : (-z).re = -z.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
