import Mathlib

theorem mg_L16_value_at_zero_61dde0b5bd  : (0 : ℝ) ^ 4 - 4 * 0 + 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
