import Mathlib

theorem mg_weil_gauss_sum_pos_47fccb297f (N : ℕ) : 0 < ∑ k ∈ Finset.range (N + 1), Real.exp (-((k : ℝ) ^ 2)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
