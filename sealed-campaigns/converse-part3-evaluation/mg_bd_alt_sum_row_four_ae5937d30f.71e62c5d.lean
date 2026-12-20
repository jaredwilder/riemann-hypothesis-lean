import Mathlib

theorem mg_bd_alt_sum_row_four_ae5937d30f  : ∑ j ∈ Finset.range 10, (-1 : ℤ) ^ j * (Nat.choose 8 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
