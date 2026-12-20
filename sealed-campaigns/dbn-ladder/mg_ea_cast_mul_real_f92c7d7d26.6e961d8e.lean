import Mathlib

theorem mg_ea_cast_mul_real_f92c7d7d26 (a b : ℝ) : ((a:ℝ):ℂ) * ((b:ℝ):ℂ) = ((a*b:ℝ):ℂ) := by
  exact Eq.symm (Complex.ofReal_mul a b)
