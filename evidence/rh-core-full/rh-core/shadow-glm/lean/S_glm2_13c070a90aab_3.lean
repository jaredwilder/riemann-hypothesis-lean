import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 1 / riemannZeta 2 = 6 / (Real.pi : ℂ) ^ 2 := by
  rw [mg_bd_zeta2_2caa1bd33c]; simp only [div_div_eq_mul_div]; ring

#print axioms check_me
