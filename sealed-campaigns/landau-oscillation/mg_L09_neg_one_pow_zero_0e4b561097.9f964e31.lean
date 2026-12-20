import Mathlib

theorem mg_L09_neg_one_pow_zero_0e4b561097  : (-1 : ℂ) ^ 0 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
