import Mathlib

theorem mg_vonMangoldt_zero_zero_336f7c4520  : (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
