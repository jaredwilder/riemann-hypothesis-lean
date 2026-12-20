import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  apply h
  rw [mg_bd_zeta2_2caa1bd33c]
  positivity

#print axioms check_me
