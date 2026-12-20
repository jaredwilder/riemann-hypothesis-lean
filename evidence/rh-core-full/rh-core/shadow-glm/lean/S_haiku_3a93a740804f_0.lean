import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  rw [riemannZeta_two, (show (Real.pi : ℂ) ^ 2 / 6 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) from by push_cast <;> ring), Complex.ofReal_re]; positivity

#print axioms check_me
