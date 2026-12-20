import Mathlib

set_option autoImplicit false

theorem msl_rh_gap_rate_bound_082 (g : Real -> Real) (c g0 : Real) (hc : 0 < c) (hrate : ∀ s : Real, 0 ≤ s → g (-s) ≤ g 0 - c * s) (hg0 : g 0 = g0) : g (-(g0 / c + 1)) < 0 := by
  have hs : (0:Real) ≤ g0 / c + 1 := by
    by_contra h
    push_neg at h
    have := hrate 0 le_rfl
    nlinarith [hc]
  have h := hrate (g0 / c + 1) hs
  rw [hg0] at h
  have hcc : c * (g0 / c + 1) = g0 + c := by field_simp
  rw [hcc] at h
  linarith
