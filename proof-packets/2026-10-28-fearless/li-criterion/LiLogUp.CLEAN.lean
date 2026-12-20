import Mathlib
open Real

theorem li_log4pi_up : Real.log (4 * Real.pi) < 2.5456 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_mul (by positivity) hpi.ne', Real.log_pow]; push_cast; ring
  have h2 := Real.log_two_lt_d9
  have h3 : Real.log Real.pi < 1.1589 := by
    have he := Real.exp_one_gt_d9
    have hp := Real.pi_lt_d2
    have : Real.log (Real.pi / Real.exp 1) ≤ Real.pi / Real.exp 1 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hpi.ne' (Real.exp_pos 1).ne', Real.log_exp] at this
    have : Real.pi / Real.exp 1 < 1.1589 := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  linarith
#print axioms li_log4pi_up
