import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  riemannZeta_ne_zero_of_one_lt_re (s := 4) (by simp)

#print axioms check_me
