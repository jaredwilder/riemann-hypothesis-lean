import Mathlib

theorem mg_vonMangoldt_two_eq_log_f3ebdf7aef  : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
