import Mathlib

theorem mg_rpos_gauss_exp_pos_421b31e78d (lam u : ℝ) : 0 < Real.exp (lam * u^1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
