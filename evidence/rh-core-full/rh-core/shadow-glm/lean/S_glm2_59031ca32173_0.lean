import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  rcases le_total 0 (Real.cos t) with hc | hc
  · have h1 : 0 ≤ 1 + Real.cos t := by linarith
    have h2 : 0 ≤ b ^ 2 := by positivity
    have h3 : 0 ≤ 1 - Real.cos t := by linarith
    have h4 : 0 ≤ a ^ 2 := by positivity
    have h5 : 0 ≤ (1 - Real.cos t) * b ^ 2 := by positivity
    nlinarith [h1 * h4, h5]
  · have h1 : 0 ≤ 1 - Real.cos t := by linarith
    have h2 : 0 ≤ a ^ 2 := by positivity
    have h3 : 0 ≤ 1 + Real.cos t := by linarith
    have h4 : 0 ≤ b ^ 2 := by positivity
    have h5 : 0 ≤ (1 + Real.cos t) * a ^ 2 := by positivity
    nlinarith [h1 * h4, h5]

#print axioms check_me
