import Mathlib

set_option autoImplicit false

theorem msl_rh_criticality_no_uniform_margin_071 (f : Nat -> Real) (hpos : ∀ k, 1 < f k) (hcrit : ∀ eps : Real, 0 < eps → ∃ k, f k < 1 + eps) : ¬ ∃ c : Real, 1 < c ∧ ∀ k, c ≤ f k := by
  rintro ⟨c, hc, hall⟩
  obtain ⟨k, hk⟩ := hcrit (c - 1) (by linarith)
  have := hall k
  linarith
