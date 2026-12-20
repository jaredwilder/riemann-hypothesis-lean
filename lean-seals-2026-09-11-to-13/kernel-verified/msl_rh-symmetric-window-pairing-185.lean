import Mathlib

set_option autoImplicit false

theorem msl_rh_symmetric_window_pairing_185 (T : ℝ) (s : ℂ) (h : completedRiemannZeta s = 0) (hT : |s.im| < T) : completedRiemannZeta (1 - s) = 0 ∧ |(1 - s).im| < T ∧ (1 - s).re - 1/2 = -(s.re - 1/2) ∧ (1 - (1 - s)) = s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [completedRiemannZeta_one_sub]; exact h
  · simpa [abs_neg] using hT
  · simp; ring
  · ring
