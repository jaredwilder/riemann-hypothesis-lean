import Mathlib

theorem mg_lag_sigma_one_lt_sigma_two_ef8b788bf6  : ArithmeticFunction.sigma 1 1 < ArithmeticFunction.sigma 1 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
