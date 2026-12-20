import Mathlib

theorem mg_weil_prime_sum_range_two_9ad5655cb1  : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 1), Real.log p = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
