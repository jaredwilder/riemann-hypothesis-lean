import Mathlib

theorem mg_node_EVEN_ea_exp_weight_ne_zer_7ef3fb665f (lam u : ℝ) : Real.exp (lam * u^2) ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
