import Mathlib

theorem mg_L15_value_at_one_d338868405  : (1 : ℝ) ^ 2 - 2 * 1 + 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
