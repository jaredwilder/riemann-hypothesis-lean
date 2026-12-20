import Mathlib

set_option autoImplicit false

theorem msl_rh_symmetric_weight_dichotomy_165b (w : ℝ → ℝ → ℝ) (hsym : ∀ x y : ℝ, w x y = w (-x) y) (x y : ℝ) : ∃ f : ℝ → ℝ → ℝ, w x y = f (x^2) y := by
  refine ⟨fun u v => w (Real.sqrt u) v, ?_⟩
  by_cases hx : 0 ≤ x
  · rw [Real.sqrt_sq hx]
  · push_neg at hx
    rw [Real.sqrt_sq_eq_abs, abs_of_neg hx, ← hsym]
