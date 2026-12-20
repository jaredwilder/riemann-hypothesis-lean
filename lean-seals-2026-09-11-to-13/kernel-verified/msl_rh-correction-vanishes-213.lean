import Mathlib

set_option autoImplicit false

theorem msl_rh_correction_vanishes_213 (r : ℝ) : Filter.Tendsto (fun ε : ℝ => ε^2/2 * Real.log r - ε^2/2 * Real.log ε + ε^2/4) (nhds 0) (nhds 0) := by
  have hml : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have hfun : (fun ε : ℝ => ε^2/2 * Real.log r - ε^2/2 * Real.log ε + ε^2/4)
      = (fun ε : ℝ => ε^2/2 * Real.log r - ε/2 * (ε * Real.log ε) + ε^2/4) := by
    funext ε
    ring
  rw [hfun]
  have hcont : Continuous
      (fun ε : ℝ => ε^2/2 * Real.log r - ε/2 * (ε * Real.log ε) + ε^2/4) := by
    exact ((continuous_pow 2).div_const 2 |>.mul continuous_const).sub
      ((continuous_id.div_const 2).mul hml) |>.add ((continuous_pow 2).div_const 4)
  have := hcont.tendsto 0
  simpa using this
