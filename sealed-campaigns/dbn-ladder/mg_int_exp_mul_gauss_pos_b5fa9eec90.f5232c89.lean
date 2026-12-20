import Mathlib

theorem mg_int_exp_mul_gauss_pos_b5fa9eec90 (lam u : ℝ) : 0 < Real.exp (lam * u ^ 4) * Real.exp (-u ^ 4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
