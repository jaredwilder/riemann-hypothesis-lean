import Mathlib
theorem r4_lagarias_n2_bounds : (∑ d ∈ Nat.divisors 2, (d:ℝ)) ≤ (3/2:ℝ) + Real.exp (3/2) * Real.log (3/2) := by
  have hq : (1:ℝ) + 3/2 + (3/2)^2/2 ≤ Real.exp (3/2) := Real.quadratic_le_exp_of_nonneg (by norm_num)
  have hl : (1:ℝ) - 1/(3/2) ≤ Real.log (3/2) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have hs : (∑ d ∈ Nat.divisors 2, (d:ℝ)) = 3 := by norm_num [Nat.divisors]
  rw [hs]
  nlinarith [Real.exp_pos (3/2)]
#print axioms r4_lagarias_n2_bounds
