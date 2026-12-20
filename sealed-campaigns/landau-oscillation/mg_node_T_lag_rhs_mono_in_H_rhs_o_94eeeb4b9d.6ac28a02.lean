import Mathlib

theorem mg_node_T_lag_rhs_mono_in_H_rhs_o_94eeeb4b9d (H : ℝ) (hH : 1 ≤ H) : Real.exp 1 ≤ Real.exp H := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
