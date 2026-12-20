import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (ha : a < 1) : ∃ s : ℂ, a ≤ s.re ∧ s.re < 1 := by
  exact fun a ha => SeqAttack_landau_oscillation_T_w0L12_box_strip_nonempty_any_a_0 a ha

#print axioms check_me
