import Mathlib

theorem mg_weil_gauss_sum_pos_65143ce75a (N : ℕ) : 0 < ∑ k ∈ Finset.range (N + 1), Real.exp (-((k : ℝ) ^ 4)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
