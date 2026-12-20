import Mathlib

theorem mg_weil_mult_gram_triangle_at_one_bb2e6d58a8  : 0 ≤ ∑ j ∈ Finset.range 1, ∑ k ∈ Finset.range 1, (((j:ℝ)+1) * ((k:ℝ)+1)) * Real.cos (Real.log ((j:ℝ)+1) - Real.log ((k:ℝ)+1)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
