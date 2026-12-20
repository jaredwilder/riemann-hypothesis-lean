import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 1 / riemannZeta 2 = 6 / (Real.pi : ℂ) ^ 2 := by
  simp only [riemannZeta_two, one_div_div]

#print axioms check_me
