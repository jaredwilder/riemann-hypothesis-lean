import Mathlib

theorem mg_sqA_exp_zero_lam_f5f75c8aec (u : ℝ) : Real.exp (0 * u^1) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
