import Mathlib

theorem mg_li_sum_range_identity_09685b93c5  : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) = N := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
