import Mathlib

theorem mg_bd_alt_sum_row_two_14f6265591  : ∑ j ∈ Finset.range 6, (-1 : ℤ) ^ j * (Nat.choose 2 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
