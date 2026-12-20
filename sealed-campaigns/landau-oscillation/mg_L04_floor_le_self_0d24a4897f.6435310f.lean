import Mathlib

theorem mg_L04_floor_le_self_0d24a4897f  : ∀ x : ℝ, 0 ≤ x → (⌊x⌋₊ : ℝ) ≤ x := by
  (expose_names; exact Nat.floor_le h)
