import Mathlib

theorem mg_int_exp_mul_gauss_pos_bb0e214feb (lam u : ℝ) : 0 < Real.exp (lam * u ^ 1) * Real.exp (-u ^ 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
