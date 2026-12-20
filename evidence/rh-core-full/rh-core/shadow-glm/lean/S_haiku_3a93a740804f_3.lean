import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  rw [riemannZeta_two]; simp [Complex.div_re, pow_two, Complex.mul_re] <;> positivity

#print axioms check_me
