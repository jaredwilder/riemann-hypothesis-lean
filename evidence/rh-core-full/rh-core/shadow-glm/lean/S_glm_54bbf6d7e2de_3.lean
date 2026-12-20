import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have h1 : 0 ≤ (p * x + q * y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (p * r - q ^ 2) * y ^ 2 := mul_nonneg hd (sq_nonneg y)
  have key : 0 ≤ p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by
    have e : p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2)
        = (p * x + q * y) ^ 2 + (p * r - q ^ 2) * y ^ 2 := by ring
    rw [e]
    linarith
  exact le_of_mul_le_mul_left key hp

#print axioms check_me
