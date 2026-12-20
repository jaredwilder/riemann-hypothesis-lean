import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  refine riemannZeta_ne_zero_of_one_lt_re ?_
  norm_num

#print axioms check_me
