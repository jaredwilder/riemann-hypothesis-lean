import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (a : ℝ) (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → s.im ≤ 0 → riemannZeta s ≠ 0 := by
  intro s hs hre him
  have h := SeqAttack_landau_oscillation_T_w0L16_reflect_strip_0 a H s hs hre him
  exact h

#print axioms check_me
