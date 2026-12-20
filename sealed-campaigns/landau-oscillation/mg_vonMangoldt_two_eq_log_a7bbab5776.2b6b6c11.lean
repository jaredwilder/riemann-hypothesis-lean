import Mathlib

theorem mg_vonMangoldt_two_eq_log_a7bbab5776  : (ArithmeticFunction.vonMangoldt 1 : ℝ) = Real.log 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
