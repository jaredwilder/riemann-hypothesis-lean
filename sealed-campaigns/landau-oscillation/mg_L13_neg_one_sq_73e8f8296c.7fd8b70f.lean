import Mathlib

theorem mg_L13_neg_one_sq_73e8f8296c  : (-1 : ℂ) ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
