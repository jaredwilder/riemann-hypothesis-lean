import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : riemannZeta 2 ≠ 0 := by
  intro h
  rw [riemannZeta_two] at h
  simp [Real.pi_ne_zero] at h

#print axioms check_me
