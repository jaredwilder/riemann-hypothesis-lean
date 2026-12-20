import Mathlib

theorem mg_nat_floor_le_of_le_f2833ac457 (N : ℕ) (x : ℝ) (hN : (N : ℝ) ≤ x) : N ≤ ⌊x⌋₊ := by
  exact Nat.le_floor hN
