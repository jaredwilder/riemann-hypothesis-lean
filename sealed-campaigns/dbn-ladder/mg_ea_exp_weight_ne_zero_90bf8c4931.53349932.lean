import Mathlib

theorem mg_ea_exp_weight_ne_zero_90bf8c4931 (lam u : ℝ) : Real.exp (lam * u^1) ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
