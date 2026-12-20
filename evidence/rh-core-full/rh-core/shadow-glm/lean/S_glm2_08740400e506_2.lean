import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  have h := mg_bd_zeta2_2caa1bd33c
  rw [h]
  exact pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)

#print axioms check_me
