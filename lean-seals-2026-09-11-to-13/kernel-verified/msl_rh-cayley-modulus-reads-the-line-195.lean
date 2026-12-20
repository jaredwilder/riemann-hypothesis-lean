import Mathlib

set_option autoImplicit false

theorem msl_rh_cayley_modulus_reads_the_line_195 (ρ : ℂ) : (Complex.normSq (ρ - 1) < Complex.normSq ρ ↔ 1/2 < ρ.re) ∧ (Complex.normSq (ρ - 1) = Complex.normSq ρ ↔ ρ.re = 1/2) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, sub_zero]
  constructor
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · constructor
    · intro h; nlinarith
    · intro h; nlinarith
