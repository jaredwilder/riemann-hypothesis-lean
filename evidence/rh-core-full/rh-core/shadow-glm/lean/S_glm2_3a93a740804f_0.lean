import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  exact (riemannZeta_re_pos_of_one_lt (by norm_num : (1 : ℝ) < 2))

#print axioms check_me
