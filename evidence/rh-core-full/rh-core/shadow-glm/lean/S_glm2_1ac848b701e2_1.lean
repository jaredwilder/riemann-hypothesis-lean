import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  obtain ⟨s, h1, h2⟩ := SeqAttack_landau_oscillation_T_w0L6_strip_nonempty_0 a ha
  exact ⟨s, le_of_lt h1, h2⟩

#print axioms check_me
