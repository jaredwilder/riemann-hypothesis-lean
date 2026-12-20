import Mathlib

theorem mg_int_exp_mul_gauss_pos_f832faef0e (lam u : ℝ) : 0 < Real.exp (lam * u ^ 2) * Real.exp (-u ^ 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
