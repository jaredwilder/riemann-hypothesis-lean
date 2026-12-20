import Mathlib

theorem mg_floor_mono_for_sweep_a2eaa4c935 (X x : ℝ) (h : X ≤ x) : ⌊X⌋₊ ≤ ⌊x⌋₊ := by
  exact Nat.floor_le_floor h
