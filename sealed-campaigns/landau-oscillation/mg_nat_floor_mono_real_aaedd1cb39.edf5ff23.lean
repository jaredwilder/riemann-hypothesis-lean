import Mathlib

theorem mg_nat_floor_mono_real_aaedd1cb39  : ∀ x y : ℝ, x ≤ y → ⌊x⌋₊ ≤ ⌊y⌋₊ := by
  (expose_names; exact Nat.floor_le_floor h)
