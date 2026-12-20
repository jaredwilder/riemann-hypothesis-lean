import Mathlib

theorem mg_prime_sum_range_zero_22fbe0b6f1  : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 0), Real.log p = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
