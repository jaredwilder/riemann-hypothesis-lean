import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have := riemannZeta_re_pos_of_one_lt (x := 2) (by norm_num)
  exact_mod_cast this

#print axioms check_me
