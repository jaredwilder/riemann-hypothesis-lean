import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  have hcast : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
  rw [hcast]
  exact (riemannZeta_pos_of_one_lt (by norm_num : (1 : ℝ) < 4)).ne'

#print axioms check_me
