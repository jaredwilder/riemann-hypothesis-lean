import Mathlib

theorem mg_L13_quarter_lt_one_3a23e7996c  : (1 / 2 : ℝ) ^ 2 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
