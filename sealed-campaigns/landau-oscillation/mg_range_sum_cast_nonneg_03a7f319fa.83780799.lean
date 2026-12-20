import Mathlib

theorem mg_range_sum_cast_nonneg_03a7f319fa  : ∀ N : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range N, (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
