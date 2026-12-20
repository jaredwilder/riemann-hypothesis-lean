import Mathlib

open scoped Real



set_option maxHeartbeats 400000 in
theorem check_me (s : ℂ) (h : ‖s - 3 / 2‖ < 3 / 2) : 0 < s.re ∧ |s.im| < 3 / 2 := by
  have e1 : (s - 3/2).re = s.re - 3/2 := by norm_num
  have e2 : (s - 3/2).im = s.im := by norm_num
  have h1 := Complex.abs_re_le_norm (s - 3/2)
  have h2 := Complex.abs_im_le_norm (s - 3/2)
  rw [e1] at h1
  rw [e2] at h2
  have h3 : |s.re - 3/2| < 3/2 := lt_of_le_of_lt h1 h
  have h4 : |s.im| < 3/2 := lt_of_le_of_lt h2 h
  exact ⟨by linarith [abs_lt.mp h3], h4⟩

#print axioms check_me
