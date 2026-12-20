import Mathlib
-- 1793147452
theorem r2_robin_12 : ((∑ d ∈ Nat.divisors 12, d : ℕ) : ℝ) < Real.exp 0.5772156649 * 12 * Real.log (Real.log 12) := by
  norm_num [Real.exp_one_gt_d9]
#print axioms r2_robin_12
