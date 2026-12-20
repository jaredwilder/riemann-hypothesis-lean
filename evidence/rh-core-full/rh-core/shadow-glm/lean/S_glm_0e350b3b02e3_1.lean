import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := mg_bd_zeta2_2caa1bd33c
  rw [h]
  apply div_pos _ (by positivity)
  exact pow_pos (by positivity) 2

#print axioms check_me
