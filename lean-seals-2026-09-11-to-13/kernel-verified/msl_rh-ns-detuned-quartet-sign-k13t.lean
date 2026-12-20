import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_detuned_quartet_sign_k13t  : ∀ (P : ℂ → ℂ), (∀ z, P (-z) = -P z) → (∀ z, P ((starRingEnd ℂ) z) = (starRingEnd ℂ) (P z)) → ∀ z : ℂ, let T := fun ζ : ℂ => P ζ * (starRingEnd ℂ) (P (-(starRingEnd ℂ) ζ)); (T z + T (-(starRingEnd ℂ) z) + T ((starRingEnd ℂ) z) + T (-z)).re = -4 * ((P z) ^ 2).re := by
  intro P hodd hconj z
  simp only [hodd, hconj, map_neg, Complex.conj_conj, neg_neg]
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, pow_two]
  ring
