import Mathlib

theorem mg_node_T_lag_rhs_nonneg_factor_s_a54d779e73 (H : ℝ) (hH : 1 ≤ H) : 0 ≤ max 0 (Real.log H) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
