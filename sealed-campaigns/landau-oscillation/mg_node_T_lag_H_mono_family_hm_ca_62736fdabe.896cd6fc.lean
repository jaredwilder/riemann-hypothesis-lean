import Mathlib

theorem mg_node_T_lag_H_mono_family_hm_ca_62736fdabe (m n : ℕ) (h : m ≤ n) : (m : ℝ) ≤ (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
