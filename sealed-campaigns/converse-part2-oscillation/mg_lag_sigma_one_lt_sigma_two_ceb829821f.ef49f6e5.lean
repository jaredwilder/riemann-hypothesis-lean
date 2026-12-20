import Mathlib

theorem mg_lag_sigma_one_lt_sigma_two_ceb829821f  : ArithmeticFunction.sigma 1 1 < ArithmeticFunction.sigma 1 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
