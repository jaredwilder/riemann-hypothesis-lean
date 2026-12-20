import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have key : 0 ≤ p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by
    nlinarith [sq_nonneg (p * x + q * y), mul_nonneg hd (sq_nonneg y)]
  exact le_of_mul_le_mul_left key hp

#print axioms check_me
