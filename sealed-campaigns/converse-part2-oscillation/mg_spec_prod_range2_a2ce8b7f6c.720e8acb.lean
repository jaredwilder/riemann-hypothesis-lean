import Mathlib

theorem mg_spec_prod_range2_a2ce8b7f6c  : (∏ p ∈ Finset.filter Nat.Prime (Finset.range 2), ((p:ℝ) / ((p:ℝ) - 1))) = 1 := by
  exact Eq.symm (Real.ext_cauchy rfl)
