import Mathlib

theorem mg_rl_cos_ofReal_cast_5bb3e85558 (t : ℝ) : Complex.cos (t:ℂ) = ((Real.cos t:ℝ):ℂ) := by
  exact Eq.symm (Complex.ofReal_cos t)
