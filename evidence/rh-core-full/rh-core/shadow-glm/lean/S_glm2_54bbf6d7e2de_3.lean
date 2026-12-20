import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have hsq : 0 ≤ (p * x + q * y) ^ 2 := sq_nonneg _
  have hysq : 0 ≤ y ^ 2 := sq_nonneg y
  have hd2 : q ^ 2 ≤ r * p := by rw [mul_comm r p]; linarith
  have hr : q ^ 2 / p ≤ r := (div_le_iff hp).mpr hd2
  have key : p * x ^ 2 + 2 * q * x * y + r * y ^ 2
      = (p * x + q * y) ^ 2 / p + (r - q ^ 2 / p) * y ^ 2 := by
    field_simp
    ring
  rw [key]
  apply add_nonneg
  · exact div_nonneg hsq hp
  · exact mul_nonneg (by linarith) hysq

#print axioms check_me
