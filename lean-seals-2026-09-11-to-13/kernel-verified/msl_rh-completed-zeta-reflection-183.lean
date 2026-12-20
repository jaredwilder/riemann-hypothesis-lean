import Mathlib

set_option autoImplicit false

theorem msl_rh_completed_zeta_reflection_183 (s : ℂ) (h : completedRiemannZeta s = 0) : completedRiemannZeta (1 - s) = 0 ∧ (1 - s).re = 1 - s.re := by
  constructor
  · rw [completedRiemannZeta_one_sub]
    exact h
  · simp
