import Mathlib

set_option autoImplicit false

theorem msl_rh_symmetric_weight_dichotomy_165c (w : ℝ → ℝ → ℝ) (hsym : ∀ x y : ℝ, w x y = w (-x) y) (x y : ℝ) : w x y = (fun u v => w (Real.sqrt u) v) (x^2) y := by
  simp only [Real.sqrt_sq_eq_abs]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · push_neg at hx
    rw [abs_of_neg hx, ← hsym]
