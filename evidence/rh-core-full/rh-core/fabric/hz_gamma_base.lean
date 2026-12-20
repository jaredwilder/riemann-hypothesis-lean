import Mathlib

theorem norm_sin_ge_sinh (a b : ℝ) (hb : 0 ≤ b) :
    Real.sinh b ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have he : Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)
      = ((Real.sin a * Real.cosh b : ℝ) : ℂ) + ((Real.cos a * Real.sinh b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    push_cast
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hn : ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2
      = (Real.sin a * Real.cosh b)^2 + (Real.cos a * Real.sinh b)^2 := by
    rw [he, Complex.sq_norm, Complex.normSq_add_mul_I]
  have hs0 : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have hc : Real.cosh b ^ 2 = Real.sinh b ^ 2 + 1 := Real.cosh_sq b
  have hsc : Real.sin a ^ 2 + Real.cos a ^ 2 = 1 := Real.sin_sq_add_cos_sq a
  have hsq : Real.sinh b ^ 2 ≤ ‖Complex.sin ((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hn]
    nlinarith [sq_nonneg (Real.sin a)]
  exact (pow_le_pow_iff_left₀ hs0 (norm_nonneg _) two_ne_zero).mp hsq

theorem gamma_quarter_product (y : ℝ) (hy : 0 < y) :
    ‖Complex.Gamma (1/4 + (y : ℂ) * Complex.I)‖ * ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖
      ≤ Real.pi / Real.sinh (Real.pi * y) := by
  set z : ℂ := 1/4 + (y : ℂ) * Complex.I with hz
  have hconj : ‖Complex.Gamma (3/4 + (y : ℂ) * Complex.I)‖ = ‖Complex.Gamma (1 - z)‖ := by
    have : (1 - z) = (starRingEnd ℂ) (3/4 + (y : ℂ) * Complex.I) := by
      rw [hz]
      simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_ofNat, map_one]
      ring
    rw [this, Complex.Gamma_conj, Complex.norm_conj]
  rw [hconj, ← norm_mul, Complex.Gamma_mul_Gamma_one_sub, norm_div]
  have hpz : (Real.pi : ℂ) * z = ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
    rw [hz]; push_cast; ring
  rw [hpz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hsp : 0 < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (by positivity)
  exact div_le_div_of_nonneg_left Real.pi_pos.le hsp (norm_sin_ge_sinh _ _ (by positivity))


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

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2

