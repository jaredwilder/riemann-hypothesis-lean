import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have h : p * x ^ 2 + 2 * q * x * y + r * y ^ 2
      = ((p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2) / p := by
    field_simp
    ring
  rw [h]
  apply div_nonneg _ (le_of_lt hp)
  exact add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg y))

#print axioms check_me
