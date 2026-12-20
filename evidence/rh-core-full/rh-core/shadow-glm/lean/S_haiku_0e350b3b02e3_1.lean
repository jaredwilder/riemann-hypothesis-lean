import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me  : 0 < (riemannZeta 2).re := by
  have h : riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
    rw [riemannZeta_two]; norm_num
  rw [h]
  simp only [Complex.ofReal_re]
  exact div_pos (pow_pos Real.pi_pos 2) (by norm_num)

#print axioms check_me
