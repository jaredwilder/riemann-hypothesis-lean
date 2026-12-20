import Mathlib

theorem mg_L19_sum_range_two_cast_8105a2f217  : ∑ j ∈ Finset.range 2, (j : ℂ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
