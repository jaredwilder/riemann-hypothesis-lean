import Mathlib

theorem mg_li_lambda_monotone_in_gamma_4508d1178d (a b L : ℝ) (hab : a ≤ b) : 1 + a / 2 - L / 2 ≤ 1 + b / 2 - L / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
