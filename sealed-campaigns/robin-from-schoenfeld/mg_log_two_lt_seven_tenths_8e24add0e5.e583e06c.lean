import Mathlib

theorem mg_log_two_lt_seven_tenths_8e24add0e5  : Real.log 1 < 7 / 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
