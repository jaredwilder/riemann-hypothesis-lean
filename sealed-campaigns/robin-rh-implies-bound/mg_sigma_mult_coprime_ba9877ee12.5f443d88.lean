import Mathlib

theorem mg_sigma_mult_coprime_ba9877ee12 (m n : ℕ) (hmn : Nat.Coprime m n) : (∑ d ∈ (m*n).divisors, d : ℕ) = (∑ d ∈ m.divisors, d : ℕ) * (∑ d ∈ n.divisors, d : ℕ) := by
  exact Nat.Coprime.sum_divisors_mul hmn
