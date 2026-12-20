import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (d : ℕ → ℝ) (hnn : ∀ N : ℕ, 0 ≤ d N) : Filter.Tendsto d Filter.atTop (nhds 0) → ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  intro h s hs hs1
  exact mg_rad_dN_to_RH_a8f2d72b90 d hnn h s (by linarith) hs1

#print axioms check_me
