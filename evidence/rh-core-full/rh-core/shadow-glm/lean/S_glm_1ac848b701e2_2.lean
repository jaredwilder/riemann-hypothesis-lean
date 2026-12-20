import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  intro a ha
  refine ⟨⟨(a + 1) / 2, 0⟩, ?_, ?_⟩
  · simpa using le_of_lt (by linarith [mg_strip_midpoint_inside_20e07467d2 a ha])
  · have := mg_strip_midpoint_inside_20e07467d2 a ha
    simpa using this.2

#print axioms check_me
