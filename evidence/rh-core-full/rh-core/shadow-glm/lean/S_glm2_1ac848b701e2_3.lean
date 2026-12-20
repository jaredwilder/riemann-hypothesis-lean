import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  have h := mg_strip_midpoint_inside_20e07467d2 a ha
  refine ⟨((a + 1) / 2 : ℂ), le_of_lt h.1, ?_⟩
  simp only [Complex.ofReal_re]
  exact h.2

#print axioms check_me
