
theorem zeta_line_bound (t : ℝ) :
    ‖riemannZeta (1/2 + (t : ℂ) * Complex.I)‖ ≤ 4 * (1 + |t|) := by
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have h0 : 0 < s.re := by rw [hs, line_re]; norm_num
  have h1 : s ≠ 1 := fun e => line_one_ne t (sub_eq_zero.mpr e.symm)
  have hem := zeta_euler_maclaurin 1 le_rfl s h0 h1
  have htail : (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) s) = emTail 1 s := rfl
  rw [htail] at hem
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Complex.one_cpow, Nat.cast_one,
    div_one] at hem
  have hT := emTail_bound 1 le_rfl s h0 h1
  have hre : s.re = 1/2 := by rw [hs, line_re]
  rw [hre, Nat.cast_one, Real.one_rpow] at hT
  have hsn : ‖s‖ ≤ 1/2 + |t| := by
    rw [hs]
    calc ‖(1/2 : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(1/2 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1/2 + |t| := by simp [Complex.norm_real]
  have hs1 : (1:ℝ)/2 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hre, Complex.one_re] at this
    norm_num at this ⊢
    linarith
  have hinv : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
    linarith
  rw [hem]
  calc ‖1 + 1 / (s - 1) - emTail 1 s‖ ≤ ‖(1:ℂ) + 1 / (s - 1)‖ + ‖emTail 1 s‖ := norm_sub_le _ _
    _ ≤ (‖(1:ℂ)‖ + ‖1 / (s - 1)‖) + ‖emTail 1 s‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (1 + 2) + ‖s‖ * 1 / (1/2) := by rw [norm_one]; gcongr
    _ ≤ 4 * (1 + |t|) := by
      have : ‖s‖ * 1 / (1/2) = 2 * ‖s‖ := by ring
      rw [this]; nlinarith [abs_nonneg t]

/-- Gamma-factor decay on the critical line (Stirling; not in Mathlib). -/
def GammaRDecay : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖Complex.Gammaℝ (1/2 + (t : ℂ) * Complex.I)‖ ≤ C * Real.exp (-(Real.pi/4) * t)

theorem xiDecay_of_gamma (hG : GammaRDecay) : XiDecay := by
  obtain ⟨C, hC⟩ := hG
  refine ⟨4 * C, fun t ht => ?_⟩
  set s : ℂ := 1/2 + (t : ℂ) * Complex.I with hs
  have hΓ : Complex.Gammaℝ s ≠ 0 :=
    Complex.Gammaℝ_ne_zero_of_re_pos (by rw [hs, line_re]; norm_num)
  have hz : riemannZeta s = completedRiemannZeta s / Complex.Gammaℝ s :=
    riemannZeta_def_of_ne_zero (line_ne_zero t)
  have hL : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    rw [hz, div_mul_cancel₀ _ hΓ]
  have hX : |Xi t| = ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ := by
    rw [← norm_mul, ← hL, hs, Xi_ofReal_eq, Complex.norm_real, Real.norm_eq_abs]
  rw [hX]
  have hzb := zeta_line_bound t
  rw [abs_of_nonneg ht] at hzb
  calc ‖riemannZeta s‖ * ‖Complex.Gammaℝ s‖ ≤ (4 * (1 + t)) * (C * Real.exp (-(Real.pi/4) * t)) :=
        mul_le_mul hzb (hC t ht) (norm_nonneg _) (by linarith)
    _ = 4 * C * (1 + t) * Real.exp (-(Real.pi/4) * t) := by ring

theorem hardy_of_gamma_decay_and_sign (hG : GammaRDecay) (hS : HardySignInput) :
    Set.Infinite {t : ℝ | riemannZeta (1/2 + t * Complex.I) = 0} :=
  hardy_of_decay_and_sign (xiDecay_of_gamma hG) hS

#print axioms zeta_line_bound
#print axioms xiDecay_of_gamma
#print axioms hardy_of_gamma_decay_and_sign
