import Mathlib

set_option autoImplicit false

theorem msl_rh_per_zero_weight_splits_211 (r : ℝ) (hr : 0 < r) : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → (Real.log (r / ρ) = Real.log r - Real.log ρ ∧ 0 ≤ ρ * Real.log (r / ρ)) := by
  intro ρ hρ0 hρr
  have h1 : Real.log (r / ρ) = Real.log r - Real.log ρ :=
    Real.log_div (ne_of_gt hr) (ne_of_gt hρ0)
  have h2 : 0 ≤ Real.log (r / ρ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hρ0]
    linarith
  constructor
  · exact h1
  · exact mul_nonneg (le_of_lt hρ0) h2
