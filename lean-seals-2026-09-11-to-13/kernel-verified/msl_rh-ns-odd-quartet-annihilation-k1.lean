import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_odd_quartet_annihilation_k1  : ∀ (k : ℂ → ℂ), (∀ w, k (-w) = -k w) → ∀ (a y : ℝ), k ((a:ℂ) + (y:ℂ) * Complex.I) + k (-((a:ℂ) + (y:ℂ) * Complex.I)) + k ((a:ℂ) - (y:ℂ) * Complex.I) + k (-((a:ℂ) - (y:ℂ) * Complex.I)) = 0 := by
  intro k hk a y
  rw [hk ((a:ℂ) + (y:ℂ) * Complex.I), hk ((a:ℂ) - (y:ℂ) * Complex.I)]
  ring
