import Mathlib

theorem mg_an_log_sum_ge_zero_at_two_38e5ef0e83  : 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range 3), Real.log p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
