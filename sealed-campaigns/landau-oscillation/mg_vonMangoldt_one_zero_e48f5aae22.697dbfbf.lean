import Mathlib

theorem mg_vonMangoldt_one_zero_e48f5aae22  : (ArithmeticFunction.vonMangoldt 1 : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
