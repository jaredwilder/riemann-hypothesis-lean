import Mathlib

theorem mg_log_two_lt_seven_tenths_7cfa83783d  : Real.log 1 < 14 / 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
