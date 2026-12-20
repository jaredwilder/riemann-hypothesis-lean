import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  have h1 : 0 ≤ (p * x + q * y) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ p * ((p * r - q ^ 2) * y ^ 2) := mul_nonneg hp (mul_nonneg hd (sq_nonneg y))
  have h4 : 0 ≤ (p * x + q * y) ^ 2 + p * ((p * r - q ^ 2) * y ^ 2) := add_nonneg h1 h2
  have h5 : (p * x + q * y) ^ 2 + p * ((p * r - q ^ 2) * y ^ 2)
      = p * (p * x ^ 2 + 2 * q * x * y + r * y ^ 2) := by ring
  rw [← h5] at h4
  by_contra hN
  push_neg at hN
  exact absurd (lt_of_le_of_lt h4 (mul_neg_of_pos_of_neg hp hN)) (lt_irrefl 0)

#print axioms check_me
