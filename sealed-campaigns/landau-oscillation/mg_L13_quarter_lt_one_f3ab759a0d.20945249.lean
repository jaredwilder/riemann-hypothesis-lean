import Mathlib

theorem mg_L13_quarter_lt_one_f3ab759a0d  : (1 / 4 : ℝ) ^ 2 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
