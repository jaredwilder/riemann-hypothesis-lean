import Mathlib

theorem mg_L16_value_at_zero_2c52fad7d7  : (0 : ℝ) ^ 2 - 2 * 0 + 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
