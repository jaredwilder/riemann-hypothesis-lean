import Mathlib

theorem mg_node_T_lag_H_mono_family_W4_L0_afc40b1744  : ∑ k ∈ Finset.Icc (1:ℕ) 1, (1 : ℝ) / (k : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
