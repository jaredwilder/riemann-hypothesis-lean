import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 4 ≠ 0 := by
  intro h
  rw [mg_bd_zeta4_7b54308e03] at h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply_fun (fun z => z * 90) at h
  simp only [mul_zero] at h
  nlinarith [pow_ne_zero 4 hpi (by exact_mod_cast Real.pi_ne_zero)]

#print axioms check_me
