import Mathlib

theorem mg_L16_value_at_zero_2adcffb45c  : (0 : ℝ) ^ 4 - 2 * 0 + 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
