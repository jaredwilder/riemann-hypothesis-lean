import Mathlib

theorem mg_floor_mono_of_le_99dcf795dd (x y : ℝ) (hxy : x ≤ y) : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
  exact Nat.floor_le_floor hxy
