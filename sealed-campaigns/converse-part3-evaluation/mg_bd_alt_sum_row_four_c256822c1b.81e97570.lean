import Mathlib

theorem mg_bd_alt_sum_row_four_c256822c1b  : ∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (Nat.choose 4 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
