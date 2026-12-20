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
#print axioms li_gamma_low
