import Mathlib

theorem mg_L13_quarter_lt_one_7ab7fe1398  : (1 / 4 : ℝ) ^ 4 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
