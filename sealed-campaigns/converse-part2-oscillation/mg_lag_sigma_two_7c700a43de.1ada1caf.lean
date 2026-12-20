import Mathlib

theorem mg_lag_sigma_two_7c700a43de  : ArithmeticFunction.sigma 1 2 = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
