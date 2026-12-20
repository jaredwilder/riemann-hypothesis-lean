import Mathlib

theorem mg_node_T_rpos_gauss_times_zero_2c08f851de (lam u : ℝ) : Real.exp (lam * u^2) * 0 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
