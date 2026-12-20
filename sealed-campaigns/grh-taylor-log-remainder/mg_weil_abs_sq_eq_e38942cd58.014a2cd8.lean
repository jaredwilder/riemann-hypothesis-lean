import Mathlib

theorem mg_weil_abs_sq_eq_e38942cd58 (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
