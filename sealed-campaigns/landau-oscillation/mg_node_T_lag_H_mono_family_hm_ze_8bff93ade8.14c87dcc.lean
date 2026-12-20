import Mathlib

theorem mg_node_T_lag_H_mono_family_hm_ze_8bff93ade8 (n : ℕ) (hn : n = 0) : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
