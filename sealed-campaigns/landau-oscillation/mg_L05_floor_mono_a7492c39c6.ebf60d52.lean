import Mathlib

theorem mg_L05_floor_mono_a7492c39c6  : ∀ x y : ℝ, 0 ≤ x → x ≤ y → ⌊x⌋₊ ≤ ⌊y⌋₊ := by
  (expose_names; exact Nat.floor_le_floor h_1)
