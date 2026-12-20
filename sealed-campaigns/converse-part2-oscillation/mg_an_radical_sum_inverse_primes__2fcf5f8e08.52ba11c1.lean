import Mathlib

theorem mg_an_radical_sum_inverse_primes__2fcf5f8e08 (N : ℕ) : 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), (1 : ℝ) / (p : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
