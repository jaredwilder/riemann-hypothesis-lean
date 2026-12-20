import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (d : ℕ → ℝ) (hnn : ∀ N : ℕ, 0 ≤ d N) : Filter.Tendsto d Filter.atTop (nhds 0) → ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  intro h
  exact mg_strip_reduce_identity_f789af5ef6 (1 / 1 : ℝ) (by norm_num) (mg_rad_dN_to_RH_a8f2d72b90 d hnn h)

#print axioms check_me
