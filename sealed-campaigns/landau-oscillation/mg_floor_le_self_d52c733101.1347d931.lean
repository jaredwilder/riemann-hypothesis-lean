import Mathlib

theorem mg_floor_le_self_d52c733101 (x : ℝ) (hx : 0 ≤ x) : (⌊x⌋₊ : ℝ) ≤ x := by
  exact Nat.floor_le hx
