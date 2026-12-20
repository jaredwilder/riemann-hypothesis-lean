import Mathlib

theorem mg_rpos_cos_ofReal_cast_49dfe984c4 (x : ℝ) : Complex.cos (x:ℂ) = ((Real.cos x : ℝ) : ℂ) := by
  exact Eq.symm (Complex.ofReal_cos x)
