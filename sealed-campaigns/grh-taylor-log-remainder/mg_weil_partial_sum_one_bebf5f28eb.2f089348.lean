import Mathlib

theorem mg_weil_partial_sum_one_bebf5f28eb (x : ℝ) : ∑ i ∈ Finset.range 1, x ^ (i + 1) / ((i : ℝ) + 1) = x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
