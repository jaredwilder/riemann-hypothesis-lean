import Mathlib

theorem mg_bd_alt_sum_row_zero_eaec9d3e73  : ∑ j ∈ Finset.range 1, (-1 : ℤ) ^ j * (Nat.choose 0 j : ℤ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
