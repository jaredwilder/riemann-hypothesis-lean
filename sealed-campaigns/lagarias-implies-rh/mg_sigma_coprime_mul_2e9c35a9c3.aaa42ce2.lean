import Mathlib

theorem mg_sigma_coprime_mul_2e9c35a9c3 (m n : ℕ) (hmn : Nat.Coprime m n) : ∑ d ∈ (m*n).divisors, d = (∑ d ∈ m.divisors, d) * (∑ d ∈ n.divisors, d) := by
  exact Nat.Coprime.sum_divisors_mul hmn
