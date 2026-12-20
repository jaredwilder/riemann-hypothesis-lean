import Mathlib

theorem mg_node_T_lag_harm_six_da68e074f3  : ∑ k ∈ Finset.range 6, (1:ℝ) / ((k:ℝ) + 1) = 49 / 20 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
