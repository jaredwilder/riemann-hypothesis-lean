import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by
  rw [Finset.sum_range_succ]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, div_one]
  rw [Finset.sum_singleton]
  simp only [pow_one, neg_one_mul, Nat.choose_succ_self, Nat.cast_one, one_mul]
  simp

#print axioms check_me
