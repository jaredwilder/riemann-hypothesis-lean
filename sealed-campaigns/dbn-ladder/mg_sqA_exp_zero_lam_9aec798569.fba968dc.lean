import Mathlib

theorem mg_sqA_exp_zero_lam_9aec798569 (u : ℝ) : Real.exp (0 * u^4) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
