import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  intro h
  rw [riemannZeta_four] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
  field_simp at h
  exact h4 h

#print axioms check_me
