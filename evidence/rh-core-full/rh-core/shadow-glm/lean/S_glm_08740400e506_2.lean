import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  have key : riemannZeta (2 : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (s := (2 : ℂ)) (by simp)
  exact key h

#print axioms check_me
