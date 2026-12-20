import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_weil_split_orbit_k3  : ∀ (x y : ℂ), (x * (starRingEnd ℂ) y + y * (starRingEnd ℂ) x).re = Complex.normSq x + Complex.normSq y - Complex.normSq (x - y) := by
  intro x y
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring
