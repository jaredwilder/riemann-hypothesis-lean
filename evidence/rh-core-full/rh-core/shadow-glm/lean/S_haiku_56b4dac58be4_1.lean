import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (C θ : ℝ) (hθ : θ < 1) (hC : 0 ≤ C) : ∀ x : ℝ, 2 ≤ x → C * x ^ θ ≤ C * x ^ (1 : ℝ) := by
  intro x hx
  have h1 : (1:ℝ) ≤ x := by linarith
  have h2 : x ^ θ ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hθ.le
  exact mul_le_mul_of_nonneg_left h2 hC

#print axioms check_me
