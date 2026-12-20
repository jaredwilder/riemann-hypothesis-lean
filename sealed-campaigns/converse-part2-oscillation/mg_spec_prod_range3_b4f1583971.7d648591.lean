import Mathlib

theorem mg_spec_prod_range3_b4f1583971  : (∏ p ∈ Finset.filter Nat.Prime (Finset.range 1), ((p:ℝ) / ((p:ℝ) - 1))) = 1 := by
  exact Eq.symm (Real.ext_cauchy rfl)
