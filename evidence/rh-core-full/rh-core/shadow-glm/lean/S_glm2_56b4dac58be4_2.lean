import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  intro x hx
  have h1 : x ^ θ ≤ x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (le_of_lt hθ)
  have h2 : 0 ≤ x ^ θ := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) θ
  exact mul_le_mul' le_rfl h1

#print axioms check_me
