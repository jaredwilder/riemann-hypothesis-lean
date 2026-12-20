import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_isolated_stripper_closing_k25  : ∀ (S L M legal W : ℝ), 0 < S → 0 ≤ L → 0 ≤ M → 0 ≤ legal → legal ≤ 2 * Real.pi * (1 + L) * S * M → W = legal - 2 * S ^ 2 → Real.pi * (1 + L) * M < S → W < 0 := by
  intro S L M legal W hS hL hM h0 hG hW hcond
  have h1 : 2 * Real.pi * (1 + L) * S * M < 2 * S ^ 2 := by nlinarith [hcond, hS]
  rw [hW]
  linarith
