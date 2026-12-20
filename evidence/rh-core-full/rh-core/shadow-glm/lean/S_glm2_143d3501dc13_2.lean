import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  have hre : (4 : ℂ).re = 4 := by norm_num
  have h1 : (1 : ℝ) < (4 : ℂ).re := by rw [hre]; norm_num
  exact riemannZeta_ne_zero_of_one_lt_re h1

#print axioms check_me
