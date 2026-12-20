import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  intro h; exact riemannZeta_ne_zero_of_one_lt_re (by norm_num) h

#print axioms check_me
