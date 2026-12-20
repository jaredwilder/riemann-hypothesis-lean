import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by
  have h4 : (2 : ℂ) + 2 * 1 = 4 := by norm_num
  have hsum : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  rw [Finset.sum_range_succ, hsum]
  simp only [Nat.choose_self, pow_one, one_mul, neg_mul, h4]
  ring

#print axioms check_me
