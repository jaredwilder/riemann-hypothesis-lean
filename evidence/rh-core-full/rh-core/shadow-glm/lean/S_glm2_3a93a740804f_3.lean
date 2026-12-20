import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h : 0 < (riemannZeta ((2 : ℝ) : ℂ)).re := riemannZeta_re_pos_of_one_lt (by norm_num)
  simpa using h

#print axioms check_me
