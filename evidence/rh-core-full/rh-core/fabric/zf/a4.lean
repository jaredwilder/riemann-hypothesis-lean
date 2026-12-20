
lemma log_bounds (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ Real.log (250 * |γ|) + 1 ≤ 15 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  refine ⟨hl2, ?_⟩
  have h250 : Real.log 250 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 6]
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma landau_zeta_core (HL : LandauLemma) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |2 - β| ≤ 7/5 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  obtain ⟨K, hK⟩ := HL 1 (7/5) (9/5) one_pos (by norm_num) (by norm_num)
  refine ⟨15 * |K| + 1, by positivity, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * I with hz
  obtain ⟨hl2, hlM⟩ := log_bounds γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hgs0 : gz s0 ≠ 0 := by
    have := gz_disk_bound γ hγ s0 (Metric.mem_closedBall_self (by norm_num))
    intro h; rw [h] at this
    have hs01 : s0 ≠ 1 := by
      intro h'; have := congrArg Complex.im h'; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
    rw [gz_of_ne hs01] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact hs01 (sub_eq_zero.mp h')
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [hs0]) h'
  have han : AnalyticOnNhd ℂ gz (Metric.closedBall s0 (9/5)) :=
    fun w _ => gz_differentiable.analyticAt w
  have hzs : z - s0 = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/5), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := hK gz s0 _ han hgs0 (gz_disk_bound γ hγ) z hzd hzeros
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hz] at this; rw [this] at hγ; simp at hγ; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr1 : (1 / (z - 1)).re ≤ 1/2 := by
    have h1 : |γ| ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1); simpa [hz] using this
    have h2 : (1 / (z - 1)).re ≤ ‖1 / (z - 1)‖ := Complex.re_le_norm _
    rw [norm_div, norm_one] at h2
    have h3 : 1 / ‖z - 1‖ ≤ 1/2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hKM : K * (Real.log (250 * |γ|) + 1) ≤ 15 * |K| * Real.log |γ| := by
    have h0 : 0 ≤ Real.log (250 * |γ|) + 1 := by
      have := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 250 * |γ|); linarith
    calc K * (Real.log (250 * |γ|) + 1) ≤ |K| * (Real.log (250 * |γ|) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * (15 * Real.log |γ|) := mul_le_mul_of_nonneg_left hlM (abs_nonneg K)
      _ = 15 * |K| * Real.log |γ| := by ring
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * I with hρ
    have hρs : ρ - s0 = ((β - 2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (7/5) := by
      rw [Metric.mem_closedBall, dist_eq_norm, hρs, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact hβ
    have hρ0 : gz ρ = 0 := by
      have hρ1 : ρ ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [hρ] at this; rw [this] at hγ; simp at hγ; linarith
      rw [gz_of_ne hρ1, hβz, mul_zero]
    have hb := hB ρ hρm hρ0
    have hzr : z - ρ = ((σ - β : ℝ) : ℂ) := by rw [hz, hρ]; push_cast; ring
    have hre1 : (1 / (z - ρ)).re = 1 / (σ - β) := by
      rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre1] at hb
    rw [hlog]; nlinarith

theorem zetaHyp3b_of_landau (HL : LandauLemma) : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := landau_zeta_core HL
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_of_landau (HL : LandauLemma) : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := landau_zeta_core HL
  refine ⟨C + 6, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _⟩ := log_bounds γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |2 - β| ≤ 7/5
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 6 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 3/5 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5/2 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, modulo ONLY the zeta-free
  Landau/Borel–Carathéodory disk lemma. -/
theorem zeta_zero_free_region_of_landau (HL : LandauLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 (zetaHyp3_of_landau HL) (zetaHyp3b_of_landau HL)
