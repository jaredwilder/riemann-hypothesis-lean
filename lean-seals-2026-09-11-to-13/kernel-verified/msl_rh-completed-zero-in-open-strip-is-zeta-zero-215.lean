import Mathlib

set_option autoImplicit false

theorem msl_rh_completed_zero_in_open_strip_is_zeta_zero_215 {z : ℂ} (hz : completedRiemannZeta z = 0) (h0 : 0 < z.re) (h1 : z.re < 1) : riemannZeta z = 0 := by
  have hzne : z ≠ 0 := by
    intro hh; rw [hh] at h0; simp at h0
  have hg : Complex.Gammaℝ z ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simpa using h0)
  have := riemannZeta_def_of_ne_zero hzne
  rw [this, hz, zero_div]
