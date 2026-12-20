import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  exact mg_zeta_ne_zero_re_ge_one (2 : ℂ) (by norm_num)

#print axioms check_me
