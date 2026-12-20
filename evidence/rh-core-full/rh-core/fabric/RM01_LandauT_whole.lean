import Mathlib

set_option maxHeartbeats 400000

/-- Landau target T, whole: one-sided psi bound with exponent theta < 1 forces no zeta zeros in theta < Re s < 1. -/
theorem RM01_LandauT_whole (θ C : ℝ) (hθ : θ < 1)
    (hψ : ∀ x : ℝ, 2 ≤ x →
      (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) :
    ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  intro s h1 h2 hz
  exact?
