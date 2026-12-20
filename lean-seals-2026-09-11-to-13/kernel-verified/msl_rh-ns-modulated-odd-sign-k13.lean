import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_modulated_odd_sign_k13  : ∀ (P : ℝ → ℂ), (∀ a, P (-a) = -P a) → ∀ a : ℝ, (P a * (starRingEnd ℂ) (P (-a))).re = -Complex.normSq (P a) := by
  intro P hP a
  rw [hP a, map_neg, mul_neg, Complex.neg_re, Complex.mul_conj, Complex.ofReal_re]
