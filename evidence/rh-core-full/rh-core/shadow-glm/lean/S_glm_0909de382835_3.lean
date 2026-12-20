import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (d : ℕ → ℝ) (hnn : ∀ N : ℕ, 0 ≤ d N) : Filter.Tendsto d Filter.atTop (nhds 0) → ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  intro h s hs hs1
  exact mg_box_mono_left_f05b786831 (1 / 2 : ℝ) 1 (by norm_num)
    (fun t _ ht => mg_zeta_ne_zero_re_gt_one_a34e3e07bd t (by linarith)) s (by linarith) hs1

#print axioms check_me
