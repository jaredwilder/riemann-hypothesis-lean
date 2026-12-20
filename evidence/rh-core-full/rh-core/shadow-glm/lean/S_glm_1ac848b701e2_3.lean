import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  intro a ha
  obtain ⟨x, hx1, hx2⟩ := SeqAttack_landau_oscillation_T_w0L2_strip_nonempty_0 a ha
  exact ⟨⟨x, 0⟩, by simpa using le_of_lt hx1, by simpa using hx2⟩

#print axioms check_me
