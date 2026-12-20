import Mathlib

theorem mg_int_exp_mul_gauss_pos_fae495c090 (lam u : ℝ) : 0 < Real.exp (lam * u ^ 1) * Real.exp (-u ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
