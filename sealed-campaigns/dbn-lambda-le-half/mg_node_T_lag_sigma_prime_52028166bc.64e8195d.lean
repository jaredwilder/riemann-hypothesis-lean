import Mathlib

theorem mg_node_T_lag_sigma_prime_52028166bc (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  exact Nat.Prime.sum_divisors hp
