import Mathlib

theorem mg_sp_functional_eq_86e2e733fb (s : ℂ) (h1 : ∀ n : ℕ, s ≠ -(n : ℂ)) (h2 : s ≠ 1) : riemannZeta (1 - s) = 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s := by
  exact riemannZeta_one_sub h1 h2
