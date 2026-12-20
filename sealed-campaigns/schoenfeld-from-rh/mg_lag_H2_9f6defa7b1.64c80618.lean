import Mathlib

theorem mg_lag_H2_9f6defa7b1  : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
