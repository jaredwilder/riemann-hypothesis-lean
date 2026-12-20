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

#print axioms norm_sin_ge_sinh
#print axioms gamma_quarter_product
