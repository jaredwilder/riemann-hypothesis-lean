import Mathlib

theorem gamma_quarter_ratio : ∃ K : ℝ, ∀ y : ℝ,
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ ≤ K * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ := by
  set I0 : ℝ := ∫ x in (0:ℝ)..1, ‖(x : ℂ) ^ ((1/4 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1/2 : ℂ) - 1)‖
  have hG2 : Complex.Gamma (1/2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG2n : 0 < ‖Complex.Gamma (1/2)‖ := norm_pos_iff.mpr hG2
  refine ⟨I0 / ‖Complex.Gamma (1/2)‖, fun y => ?_⟩
  set s : ℂ := 1/4 + (y : ℂ) * Complex.I with hs
  have hsre : 0 < s.re := by rw [hs]; simp
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral hsre (show 0 < (1/2 : ℂ).re by norm_num)
  have hsum : s + 1/2 = 3/4 + (y : ℂ) * Complex.I := by rw [hs]; ring
  rw [hsum] at hβ
  have hB : ‖Complex.betaIntegral s (1/2)‖ ≤ I0 := by
    unfold Complex.betaIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [norm_mul, norm_mul]
    congr 1
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      have h1 : s - 1 ≠ 0 := by
        intro e; have := congrArg Complex.re e; rw [hs] at this; simp at this; norm_num at this
      have h2 : (1/4 : ℂ) - 1 ≠ 0 := by norm_num
      rw [Complex.ofReal_zero, Complex.zero_cpow h1, Complex.zero_cpow h2]
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h0]
      congr 1
      rw [hs]; simp
  have hmain : ‖Complex.Gamma s‖ * ‖Complex.Gamma (1/2)‖
      ≤ ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ * I0 := by
    rw [← norm_mul, hβ, norm_mul]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hG2n]
  linarith [mul_comm I0 ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖]

#print axioms gamma_quarter_ratio
