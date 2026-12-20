import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → s.im ≤ 0 → riemannZeta s ≠ 0 := by
  intro s h1 h2 h3
  have hc := H (starRingEnd ℂ s) (by simpa using h1) (by simpa using h2) (by simpa using h3)
  intro h0
  apply hc
  rw [riemannZeta_conj, h0, map_zero]

#print axioms check_me
