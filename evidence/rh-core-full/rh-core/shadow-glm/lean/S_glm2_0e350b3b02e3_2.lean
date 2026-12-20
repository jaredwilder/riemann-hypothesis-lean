import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h : (1:ℝ) < 2 := by norm_num
  exact riemannZeta_pos_of_one_lt h |>.re_pos_of_pos (by norm_num)

#print axioms check_me
