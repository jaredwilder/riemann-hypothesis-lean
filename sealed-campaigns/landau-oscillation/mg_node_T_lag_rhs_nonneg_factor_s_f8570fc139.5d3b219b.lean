import Mathlib

theorem mg_node_T_lag_rhs_nonneg_factor_s_f8570fc139 (H : ℝ) (hH : H = 1) : 0 ≤ Real.exp H * Real.log H := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
