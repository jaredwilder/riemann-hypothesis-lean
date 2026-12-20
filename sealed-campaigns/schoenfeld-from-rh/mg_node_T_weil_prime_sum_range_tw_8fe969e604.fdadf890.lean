import Mathlib

theorem mg_node_T_weil_prime_sum_range_tw_8fe969e604  : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 2), Real.log p = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
