import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have key : p * (p*x^2 + 2*q*x*y + r*y^2) = (p*x+q*y)^2 + (p*r - q^2)*y^2 := by ring
  have h2 : 0 ≤ p * (p*x^2 + 2*q*x*y + r*y^2) := by
    rw [key]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg y))
  by_contra hneg
  push_neg at hneg
  have h3 := mul_neg_of_pos_of_neg hp hneg
  linarith

#print axioms check_me
