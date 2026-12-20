import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  intro x hx
  have h1 : x ^ θ ≤ x ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (le_of_lt hθ)
  exact mul_le_mul_left' h1 C

#print axioms check_me
