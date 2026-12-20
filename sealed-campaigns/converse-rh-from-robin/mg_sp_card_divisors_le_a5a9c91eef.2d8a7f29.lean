import Mathlib

theorem mg_sp_card_divisors_le_a5a9c91eef (n : ℕ) : n.divisors.card ≤ n := by
  exact Nat.card_divisors_le_self n
