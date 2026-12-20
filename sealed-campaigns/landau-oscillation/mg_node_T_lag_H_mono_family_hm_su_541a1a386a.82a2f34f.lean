import Mathlib

theorem mg_node_T_lag_H_mono_family_hm_su_541a1a386a (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
