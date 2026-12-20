import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  have h2 : (Real.pi : ℂ) ^ 2 / 6 = 0 := by rw [← mg_bd_zeta2_2caa1bd33c]; exact h
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact pow_ne_zero 2 hp h2

#print axioms check_me
