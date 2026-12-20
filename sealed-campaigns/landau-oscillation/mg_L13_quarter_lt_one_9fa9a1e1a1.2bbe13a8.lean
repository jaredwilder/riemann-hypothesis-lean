import Mathlib

theorem mg_L13_quarter_lt_one_9fa9a1e1a1  : (1 / 2 : ℝ) ^ 4 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
