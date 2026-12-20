import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h2 : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := mg_bd_zeta2_2caa1bd33c
  have hpi : 0 < (Real.pi : ℝ) := Real.pi_pos
  have : 0 < ((Real.pi : ℝ) ^ 2 / 6 : ℂ).re := by
    simp [Complex.div_re, Complex.ofReal_re, Complex.ofReal_pow]
    nlinarith [hpi]
  rw [h2] at this
  exact this

#print axioms check_me
