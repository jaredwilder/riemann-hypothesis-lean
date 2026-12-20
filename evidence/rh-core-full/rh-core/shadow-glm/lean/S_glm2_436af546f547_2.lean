import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by
  have h4 : (2 : ℂ) + 2 * 1 = 4 := by norm_num
  have hsum : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    simp
  calc ∑ j ∈ Finset.range 2, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ)))
      = (∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 1 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))))
        + (-1 : ℂ) ^ 1 * (Nat.choose 1 1 : ℂ) / riemannZeta (2 + 2 * 1) := Finset.sum_range_succ _ 2
    _ = 1 / riemannZeta 2 + (-1 : ℂ) * 1 / riemannZeta 4 := by
        rw [hsum, h4]
        norm_num
    _ = 1 / riemannZeta 2 - 1 / riemannZeta 4 := by ring

#print axioms check_me
