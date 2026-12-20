import Mathlib

set_option autoImplicit false

theorem msl_rh_refutation_beats_decision_098 (H : Type) (W : H -> Real) (h0 : H) (hneg : W h0 < 0) : ¬ (∀ h : H, 0 ≤ W h) ∧ (∀ tol : Real, 0 < tol → tol ≤ |W h0| → W h0 ≠ 0) := by
  constructor
  · intro hall
    exact absurd (hall h0) (not_le.mpr hneg)
  · intro tol htol hle
    intro hz
    rw [hz] at hle
    simp at hle
    linarith
