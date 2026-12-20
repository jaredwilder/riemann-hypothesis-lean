import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  exact mg_zeta_real_gt_one_ne_zero_fe510e0d1f 2 (by norm_num)

#print axioms check_me
