import Mathlib

theorem mg_lag_n1_sigma_7828e8a6db  : (ArithmeticFunction.sigma 1 1 : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
