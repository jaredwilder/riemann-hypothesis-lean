import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  have key : riemannZeta ((2 : ℝ) : ℂ) ≠ 0 := mg_zeta_real_gt_one_ne_zero_fe510e0d1f 2 (by norm_num)
  exact key h

#print axioms check_me
