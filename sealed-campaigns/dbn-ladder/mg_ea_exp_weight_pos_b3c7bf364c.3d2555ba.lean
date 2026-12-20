import Mathlib

theorem mg_ea_exp_weight_pos_b3c7bf364c (lam u : ℝ) : 0 < Real.exp (lam * u^2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
