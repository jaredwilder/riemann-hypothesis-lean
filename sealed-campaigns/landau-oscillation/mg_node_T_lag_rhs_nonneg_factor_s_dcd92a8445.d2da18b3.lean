import Mathlib

theorem mg_node_T_lag_rhs_nonneg_factor_s_dcd92a8445 (H : ℝ) (hH : 1 ≤ H) : 0 ≤ (Real.exp H * Real.log H) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
