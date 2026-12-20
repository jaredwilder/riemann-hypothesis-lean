import Mathlib

theorem mg_sqA_exp_zero_lam_5a01069c39 (u : ℝ) : Real.exp (0 * u^2) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
