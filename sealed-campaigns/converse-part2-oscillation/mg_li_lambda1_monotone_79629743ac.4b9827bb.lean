import Mathlib

theorem mg_li_lambda1_monotone_79629743ac (a b L : ℝ) (h : a ≤ b) : 1 + a / 2 - L / 2 ≤ 1 + b / 2 - L / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
