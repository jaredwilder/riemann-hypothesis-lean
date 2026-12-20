import Mathlib

set_option autoImplicit false

theorem msl_rh_strip_zero_sets_agree_191b (s : ℂ) (hre : 0 < s.re) : riemannZeta s = 0 ↔ completedRiemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hre
    simp at hre
  have hG : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hG
  · intro h
    exact Or.inl h
