import Mathlib

theorem mg_li_mertens_prod_3_e9d359a505  : ∏ p ∈ Finset.filter Nat.Prime (Finset.range 2), ((p:ℝ) / ((p:ℝ) - 1)) = 1 := by
  exact Eq.symm (Real.ext_cauchy rfl)
