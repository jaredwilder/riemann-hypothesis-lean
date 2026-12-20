import Mathlib

theorem mg_sigma_mult_coprime_8067a75bc4 (m n : ℕ) (hmn : Nat.Coprime m n) : ∑ d ∈ (m * n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  exact Nat.Coprime.sum_divisors_mul hmn
