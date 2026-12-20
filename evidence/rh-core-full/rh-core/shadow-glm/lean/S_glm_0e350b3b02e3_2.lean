import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h := riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)
  exact h

#print axioms check_me
