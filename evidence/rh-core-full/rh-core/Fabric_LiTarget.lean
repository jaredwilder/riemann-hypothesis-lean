import Mathlib
open Real

theorem li_gamma_low : (0.5456 : ℝ) < Real.eulerMascheroniConstant := by
  have h1 : Real.eulerMascheroniSeq 15 < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 15
  have h2 : Real.log 16 < 4 * 0.6931471808 := by
    have : (16:ℝ) = 2^4 := by norm_num
    rw [this, Real.log_pow]; push_cast
    have := Real.log_two_lt_d9; linarith
  have h3 : Real.eulerMascheroniSeq 15 = (harmonic 15 : ℚ) - Real.log 16 := by
    simp [Real.eulerMascheroniSeq]; norm_num
  have h4 : ((harmonic 15 : ℚ) : ℝ) = 1195757/360360 := by
    have : (harmonic 15 : ℚ) = 1195757/360360 := by
      simp [harmonic, Finset.sum_range_succ]; norm_num
    rw [this]; norm_num
  rw [h4] at h3
  linarith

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

theorem li_lambda1 : (0 : ℝ) < 1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 := by
  have := li_gamma_low; have := li_log4pi_up; linarith
#print axioms li_lambda1
