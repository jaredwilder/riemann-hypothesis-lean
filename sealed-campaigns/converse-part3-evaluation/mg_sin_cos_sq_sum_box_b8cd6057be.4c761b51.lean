import Mathlib

theorem mg_sin_cos_sq_sum_box_b8cd6057be  : ∀ k ∈ Finset.range 12, ∑ j ∈ Finset.range (k + 1), (1 : ℕ) = k + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
