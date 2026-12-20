import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  exact riemannZeta_ne_zero_of_one_le_re (by simp)

#print axioms check_me
