import Mathlib

theorem mg_an_factorial_le_66398db592 (N : ℕ) : Nat.factorial N ≤ N^N := by
  exact Nat.factorial_le_pow N
