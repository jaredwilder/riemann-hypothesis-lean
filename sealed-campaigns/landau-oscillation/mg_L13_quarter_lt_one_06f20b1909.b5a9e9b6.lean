import Mathlib

theorem mg_L13_quarter_lt_one_06f20b1909  : (1 / 8 : ℝ) ^ 4 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
