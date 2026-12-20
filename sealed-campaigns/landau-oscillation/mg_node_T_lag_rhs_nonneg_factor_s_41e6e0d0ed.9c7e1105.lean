import Mathlib

theorem mg_node_T_lag_rhs_nonneg_factor_s_41e6e0d0ed (H : ℝ) (hH : 1 ≤ H) : 0 ≤ Real.exp H * max 0 (Real.log H) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
