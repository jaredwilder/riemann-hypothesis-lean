import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  norm_num

#print axioms check_me
