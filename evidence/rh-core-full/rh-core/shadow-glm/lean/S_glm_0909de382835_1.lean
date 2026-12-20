import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (d : ℕ → ℝ) (hnn : ∀ N : ℕ, 0 ≤ d N) : Filter.Tendsto d Filter.atTop (nhds 0) → ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  intro h s hs hs1
  exact mg_zeta_ne_zero_re_gt_one_a34e3e07bd s (by linarith)

#print axioms check_me
