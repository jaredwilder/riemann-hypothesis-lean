import Mathlib

theorem mg_lag_sigma1_6d4c313e91  : ((ArithmeticFunction.sigma 1 1 : ℕ) : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
