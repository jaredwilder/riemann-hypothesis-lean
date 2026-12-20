import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.choose_succ_self, Nat.cast_one, pow_zero, pow_one, one_mul, neg_one_mul]
  norm_num
  simp

#print axioms check_me
