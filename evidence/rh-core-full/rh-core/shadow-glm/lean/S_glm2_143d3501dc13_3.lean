import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  have hcast : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [hcast]
  exact mg_zeta_real_gt_one_ne_zero_fe510e0d1f (4 : ℝ) (by norm_num)

#print axioms check_me
