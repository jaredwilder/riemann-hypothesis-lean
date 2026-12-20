import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  have h2 : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := by
    apply div_ne_zero
    · exact pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
    · exact by norm_num
  rw [mg_bd_zeta2_2caa1bd33c] at h
  exact h2 h

#print axioms check_me
