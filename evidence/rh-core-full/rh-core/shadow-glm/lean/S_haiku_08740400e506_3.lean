import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  rw [riemannZeta_two] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (div_ne_zero (pow_ne_zero 2 hpi) (by norm_num)) h

#print axioms check_me
