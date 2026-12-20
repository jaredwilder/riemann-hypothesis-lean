import Mathlib

theorem mg_bd_choose_pos_f30f5fe2a9 (k j : ℕ) (hj : j ≤ k) : 0 < Nat.choose k j := by
  exact Nat.choose_pos hj
