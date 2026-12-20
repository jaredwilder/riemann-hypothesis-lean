import Mathlib

theorem mg_lag_log_harmonic_one_zero_3b938ee0a4  : Real.log ((harmonic 1 : ℚ) : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
