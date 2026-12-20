
lemma gz_disk_bound3 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((3/2:ℂ) + (γ:ℂ) * Complex.I) (29/20),
      ‖gz w‖ ≤ Real.exp (Real.log (13000 * |γ| ^ 2)) * ‖gz ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 11/20 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 3 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith
  have hwm1 : 11/20 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ 3 * |γ| := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 52 * |γ| := by
    have a : 1 / ‖w - 1‖ ≤ 20/11 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 20 * (|γ| + 3) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ 3 * |γ| * (52 * |γ|) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * (1 / (81 * |γ|)) ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (zeta_three_halves_lower γ hγ) (by positivity) (norm_nonneg _)
  have hgs0' : 1 / 81 ≤ ‖gz s0‖ := by
    have : |γ| * (1 / (81 * |γ|)) = 1 / 81 := by field_simp
    linarith
  calc ‖gz w‖ ≤ 3 * |γ| * (52 * |γ|) := hg
    _ ≤ 13000 * |γ| ^ 2 * (1 / 81) := by nlinarith
    _ ≤ 13000 * |γ| ^ 2 * ‖gz s0‖ := by gcongr

lemma log_bounds3 (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ 0 ≤ Real.log (13000 * |γ| ^ 2) ∧
      Real.log (13000 * |γ| ^ 2) + 1 ≤ 24 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  have hγ0 : 0 < |γ| := by linarith
  refine ⟨hl2, Real.log_nonneg (by nlinarith), ?_⟩
  have h13 : Real.log 13000 < 10 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 10]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; linarith

lemma gz_disk_bound_real3 :
    ∀ w ∈ Metric.closedBall (3/2:ℂ) (29/20),
      ‖gz w‖ ≤ Real.exp (Real.log 120) * ‖gz (3/2:ℂ)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Real.exp_log (by norm_num)]
  have hs01 : (3/2:ℂ) ≠ 1 := by norm_num
  have hg0 : 1 ≤ ‖gz (3/2:ℂ)‖ := by
    rw [gz_of_ne hs01, norm_mul]
    have hb := (QL.zeta_real_bounds (σ := 3/2) (by norm_num)).1
    have e : ((3/2:ℝ):ℂ) = (3/2:ℂ) := by push_cast; ring
    rw [e] at hb
    have h1 : (2:ℝ) ≤ ‖riemannZeta (3/2:ℂ)‖ :=
      le_trans (by norm_num at hb ⊢; linarith) (Complex.re_le_norm _)
    have h2 : ‖(3/2:ℂ) - 1‖ = 1/2 := by norm_num
    rw [h2]; linarith
  have hre := Complex.abs_re_le_norm (w - 3/2)
  have hre' : (w - 3/2).re = w.re - 3/2 := by simp
  rw [hre'] at hre
  have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hnw : ‖w‖ ≤ 59/20 := by
    have := norm_add_le (3/2:ℂ) (w - 3/2)
    simp only [add_sub_cancel] at this
    have h32 : ‖(3/2:ℂ)‖ = 3/2 := by norm_num
    linarith
  have hwm1' : ‖w - 1‖ ≤ 39/20 := by
    have := norm_add_le ((1/2:ℂ)) (w - 3/2)
    have e : (1/2:ℂ) + (w - 3/2) = w - 1 := by ring
    rw [e] at this
    have h12 : ‖(1/2:ℂ)‖ = 1/2 := by norm_num
    linarith
  by_cases hw1 : w = 1
  · rw [hw1, gz_one, norm_one]; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hn1 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  have hg : ‖gz w‖ ≤ 1 + ‖w - 1‖ * (1 + ‖w‖ / w.re) := by
    rw [gz_of_ne hw1, norm_mul]
    have : ‖w - 1‖ * (1 / ‖w - 1‖) = 1 := by field_simp
    nlinarith
  have hq : ‖w‖ / w.re ≤ 59 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ 39/20 * 60 :=
    mul_le_mul hwm1' (by linarith) (by positivity) (by norm_num)
  nlinarith

theorem zetaHyp1_grow : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + 140 * (Real.log 120 + 1) := by
  intro σ hσ1 hσ2
  set z : ℂ := (σ:ℂ) with hz
  have hs01 : (3/2:ℂ) ≠ 1 := by norm_num
  have hgs0 : gz (3/2:ℂ) ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    norm_num
  have hM0 : (0:ℝ) ≤ Real.log 120 := Real.log_nonneg (by norm_num)
  have hzd : ‖z - 3/2‖ ≤ 1/2 := by
    have : z - 3/2 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall (3/2:ℂ) (7/10), gz w = 0 → w.re < z.re := by
    intro w hw hw0
    obtain ⟨hw1, hzw⟩ := gz_zero hw0
    exfalso
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := Complex.abs_re_le_norm (w - 3/2)
    have him := Complex.abs_im_le_norm (w - 3/2)
    have hre' : (w - 3/2).re = w.re - 3/2 := by simp
    have him' : (w - 3/2).im = w.im := by simp
    rw [hre'] at hre; rw [him'] at him
    have hwr : 3/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hwi : |w.im| ≤ 7/10 := by linarith
    rcases lt_or_ge w.re 1 with hl | hg
    · exact KK.core_zero_free_35_710 w hwr hl hwi hzw
    · exact riemannZeta_ne_zero_of_one_le_re hg hzw
  obtain ⟨hA, -⟩ := landau_entire (r1 := 1/2) (r2 := 7/10) (R := 29/20) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 gz_disk_bound_real3 hzd hzeros
  have hconst : (8 * (Real.log 120 + 1) * (7/10) / (7/10 - 1/2) ^ 2 : ℝ)
      = 140 * (Real.log 120 + 1) := by norm_num; ring
  rw [hconst] at hA
  have hz1 : z ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hzre] at this; simp at this; linarith
  have hzz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; linarith)
  have hrel := gz_logderiv hz1 hzz
  have hlog : (-deriv riemannZeta z / riemannZeta z).re = (-deriv gz z / gz z).re + (1 / (z - 1)).re := by
    rw [hrel]; simp
  have hr : (1 / (z - 1)).re = 1 / (σ - 1) := by
    have : (1 / (z - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by rw [hz]; push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlog, hr]; linarith

lemma zeta_landau_core_grow : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ (140 * 24 + 1) * Real.log |γ| ∧
    ∀ β : ℝ, |3/2 - β| ≤ 7/10 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (140 * 24 + 1) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  obtain ⟨hl2, hM0, hlM⟩ := log_bounds3 γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hgs0 : gz s0 ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp [hs0]; norm_num
  have hzs : z - s0 = ((σ - 3/2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/2 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/10), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := landau_entire (r1 := 1/2) (r2 := 7/10) (R := 29/20) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 (gz_disk_bound3 γ hγ) hzd hzeros
  have hconst : (8 * (Real.log (13000 * |γ| ^ 2) + 1) * (7/10) / (7/10 - 1/2) ^ 2 : ℝ)
      = 140 * (Real.log (13000 * |γ| ^ 2) + 1) := by norm_num; ring
  rw [hconst] at hA hB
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
  have hKM : 140 * (Real.log (13000 * |γ| ^ 2) + 1) ≤ 140 * 24 * Real.log |γ| := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
    have hρs : ρ - s0 = ((β - 3/2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (7/10) := by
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

theorem zetaHyp3_grow : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
    riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ ((140 * 24 + 1) + 10) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ β h1 h2 hβσ hβz
  obtain ⟨hl2, _, _⟩ := log_bounds3 γ hγ
  obtain ⟨hA, hB⟩ := zeta_landau_core_grow γ hγ σ h1 h2
  by_cases hβ : |3/2 - β| ≤ 7/10
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 10 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 4/5 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

theorem zeta_zero_free_region_grow :
    ∀ σ t : ℝ, 2 ≤ |t| →
      1 - (1 / (14 * (6 * |140 * (Real.log 120 + 1)| + 4 * |((140 * 24 + 1) + 10 : ℝ)|
        + 2 * |(140 * 24 + 1 : ℝ)| + 1))) / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_explicit_of _ _ _ zetaHyp1_grow zetaHyp3_grow
    (fun γ hγ σ h1 h2 => (zeta_landau_core_grow γ hγ σ h1 h2).1)

/-- c = 1/353458 (was 1/30000000). -/
theorem dvp_explicit_grow : ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / 353458) / Real.log |t| < σ →
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  intro σ t ht hσ
  apply zeta_zero_free_region_grow σ t ht
  have hl120 : Real.log 120 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 5]
  have hl0 : 0 ≤ Real.log 120 := Real.log_nonneg (by norm_num)
  have hL : 0 < Real.log |t| := Real.log_pos (by linarith)
  have e1 : |140 * (Real.log 120 + 1)| = 140 * (Real.log 120 + 1) := abs_of_nonneg (by positivity)
  have e2 : |((140 * 24 + 1) + 10 : ℝ)| = (140 * 24 + 1) + 10 := abs_of_nonneg (by norm_num)
  have e3 : |(140 * 24 + 1 : ℝ)| = 140 * 24 + 1 := abs_of_nonneg (by norm_num)
  rw [e1, e2, e3]
  have hK : 14 * (6 * (140 * (Real.log 120 + 1)) + 4 * ((140 * 24 + 1) + 10) + 2 * (140 * 24 + 1) + 1)
      ≤ 353458 := by nlinarith
  have hKp : 0 < 14 * (6 * (140 * (Real.log 120 + 1)) + 4 * ((140 * 24 + 1) + 10) + 2 * (140 * 24 + 1) + 1) := by
    positivity
  have : 1 / 353458 ≤ 1 / (14 * (6 * (140 * (Real.log 120 + 1)) + 4 * ((140 * 24 + 1) + 10)
      + 2 * (140 * 24 + 1) + 1)) := one_div_le_one_div_of_le hKp hK
  have : (1 / 353458) / Real.log |t| ≤ (1 / (14 * (6 * (140 * (Real.log 120 + 1)) + 4 * ((140 * 24 + 1) + 10)
      + 2 * (140 * 24 + 1) + 1))) / Real.log |t| := div_le_div_of_nonneg_right this hL.le
  linarith

#print axioms zeta_zero_free_region_grow
#print axioms dvp_explicit_grow
