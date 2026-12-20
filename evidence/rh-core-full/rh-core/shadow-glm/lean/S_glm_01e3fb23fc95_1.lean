import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  exact h (by rw [mg_bd_zeta2_2caa1bd33c]; exact div_ne_zero Real.pi_ne_zero (by norm_num))

#print axioms check_me
