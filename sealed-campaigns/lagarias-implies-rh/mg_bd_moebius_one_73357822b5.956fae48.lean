import Mathlib

theorem mg_bd_moebius_one_73357822b5  : ((ArithmeticFunction.moebius 1 : ℤ) : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
