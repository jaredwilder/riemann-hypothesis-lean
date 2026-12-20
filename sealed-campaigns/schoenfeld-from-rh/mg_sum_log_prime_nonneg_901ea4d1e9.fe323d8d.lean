import Mathlib

theorem mg_sum_log_prime_nonneg_901ea4d1e9 (n : ℕ) : 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range n), Real.log p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
