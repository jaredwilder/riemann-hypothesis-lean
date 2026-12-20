import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by
  have h0 : (Nat.choose 1 0 : ℂ) = 1 := by simp
  have h1 : (Nat.choose 1 1 : ℂ) = 1 := by simp
  have hz : (2 : ℂ) + 2 * (1 : ℂ) = 4 := by norm_num
  rw [Finset.sum_range_succ, Finset.sum_singleton, h0, h1, hz]
  simp

#print axioms check_me
