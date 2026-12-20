import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 3, ((-1 : ℂ) ^ j * (Nat.choose 2 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 2 / riemannZeta 4 + 1 / riemannZeta 6 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have : (Nat.choose 2 1 : ℂ) = 2 := by decide
  simp [this, Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one, pow_two]
  ring

#print axioms check_me
