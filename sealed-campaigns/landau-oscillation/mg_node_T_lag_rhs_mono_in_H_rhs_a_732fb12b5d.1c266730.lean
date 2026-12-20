import Mathlib

theorem mg_node_T_lag_rhs_mono_in_H_rhs_a_732fb12b5d (H K E : ℝ) (h : H ≤ K) : H + E ≤ K + E := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
