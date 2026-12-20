import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (t : ℝ) : 0 ≤ 2 + 2 * Real.cos t := by
  have h1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have h2 : -1 ≤ Real.cos t := by
    have h := Real.cos_le_one (t + Real.pi)
    rw [Real.cos_add_pi] at h
    linarith
  nlinarith [h1, h2]

#print axioms check_me
