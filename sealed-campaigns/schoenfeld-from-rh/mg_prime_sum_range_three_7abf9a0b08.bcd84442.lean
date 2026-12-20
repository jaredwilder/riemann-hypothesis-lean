import Mathlib

theorem mg_prime_sum_range_three_7abf9a0b08  : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 1), Real.log p = Real.log 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
