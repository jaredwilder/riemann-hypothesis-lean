import Mathlib

theorem mg_node_T_lag_harm_two_e22fe47b23  : ∑ k ∈ Finset.range 2, (1:ℝ) / ((k:ℝ) + 1) = 3 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
