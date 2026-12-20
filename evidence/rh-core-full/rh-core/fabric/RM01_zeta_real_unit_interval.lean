import Mathlib

set_option maxHeartbeats 400000

/-- W4, whole: zeta has no real zeros in (0,1). -/
theorem RM01_zeta_real_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  exact?
