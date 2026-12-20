import Mathlib

theorem mg_bd_alt_sum_row_one_84a963f236  : ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
