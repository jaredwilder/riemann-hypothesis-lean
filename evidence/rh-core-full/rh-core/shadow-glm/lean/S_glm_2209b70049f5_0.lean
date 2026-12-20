import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 3, ((-1 : ℂ) ^ j * (Nat.choose 2 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 2 / riemannZeta 4 + 1 / riemannZeta 6 := by
  simp [Finset.sum_range_succ, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self,
  pow_zero, pow_one, pow_two]

#print axioms check_me
