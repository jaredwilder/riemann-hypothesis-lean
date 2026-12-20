import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_one_window_certificate_k51  : ∀ (W legal D G S : ℝ), W = legal - D → 0 ≤ legal → legal ≤ G → D ≤ G - W ∧ (G - W < 2 * S ^ 2 → D < 2 * S ^ 2) := by
  intro W legal D G S hW h0 hG
  refine ⟨by linarith, fun h => by linarith⟩
