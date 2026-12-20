import Mathlib

theorem mg_log_two_lt_seven_tenths_0fb5d86d5e  : Real.log 1 < 3 / 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
