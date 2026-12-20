import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a b t : ℝ) : 0 ≤ a ^ 2 * (1 + Real.cos t) + b ^ 2 * (1 - Real.cos t) := by
  rcases le_total 0 (Real.cos t) with hc | hc
  · have h1 : 0 ≤ 1 + Real.cos t := by linarith
    have h2 : 0 ≤ 1 - Real.cos t := by
      have := Real.cos_le_one t
      linarith
    have h3 : 0 ≤ a ^ 2 := by positivity
    have h4 : 0 ≤ b ^ 2 := by positivity
    have h5 : 0 ≤ (1 + Real.cos t) * a ^ 2 := by positivity
    have h6 : 0 ≤ (1 - Real.cos t) * b ^ 2 := by positivity
    nlinarith [h5, h6]
  · have h1 : 0 ≤ 1 - Real.cos t := by linarith
    have h2 : 0 ≤ 1 + Real.cos t := by
      have hneg : -1 ≤ Real.cos t := Real.neg_one_le_cos t
      linarith
    have h3 : 0 ≤ a ^ 2 := by positivity
    have h4 : 0 ≤ b ^ 2 := by positivity
    have h5 : 0 ≤ (1 + Real.cos t) * a ^ 2 := by positivity
    have h6 : 0 ≤ (1 - Real.cos t) * b ^ 2 := by positivity
    nlinarith [h5, h6]

#print axioms check_me
