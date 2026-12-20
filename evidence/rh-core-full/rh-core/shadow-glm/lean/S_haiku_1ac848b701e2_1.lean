import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  refine ⟨(((a + 1) / 2 : ℝ) : ℂ), ?_⟩
  constructor
  · simp only [Complex.ofReal_re]; linarith
  · simp only [Complex.ofReal_re]; linarith

#print axioms check_me
