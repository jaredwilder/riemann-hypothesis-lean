import Mathlib

theorem mg_L08_neg_one_pow_one_bce3977192  : (-1 : ℂ) ^ 1 = -1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
