import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem check_me (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannZeta_def_of_ne_zero hs0]
  constructor
  · intro h
    rw [div_eq_zero_iff] at h
    exact h.resolve_right hG
  · intro h
    rw [h, zero_div]

#print axioms check_me
