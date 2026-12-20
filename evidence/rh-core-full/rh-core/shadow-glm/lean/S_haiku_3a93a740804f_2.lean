import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  rw [riemannZeta_two, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]; positivity

#print axioms check_me
