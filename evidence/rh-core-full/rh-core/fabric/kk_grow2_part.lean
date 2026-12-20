

/-! ## kk_grow2: re-centred Landau ball at 11/10 + iγ. -/

lemma zeta_eleven_tenths_lower (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1 / (3993 * |γ|) ≤ ‖riemannZeta ((11/10:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hq := QL.zeta_quant_lower (σ := 11/10) (by norm_num) γ
  have e1 : (((11/10:ℝ)):ℂ) + Complex.I * γ = (11/10:ℂ) + (γ:ℂ) * Complex.I := by push_cast; ring
  have e2 : (((11/10:ℝ)):ℂ) + 2 * Complex.I * γ = (((11/10:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2] at hq
  have hγ0 : 0 < |γ| := by linarith
  set s2 : ℂ := (((11/10:ℝ)):ℂ) + (((2*γ:ℝ)):ℂ) * Complex.I with hs2
  have hs2re : s2.re = 11/10 := by simp [hs2]
  have hs2im : s2.im = 2 * γ := by simp [hs2]
  have hs21 : s2 ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hs2re] at this; norm_num at this
  have hg := zeta_growth_raw s2 (by rw [hs2re]; norm_num) hs21
  have hn1 : 2 * |γ| ≤ ‖s2 - 1‖ := by
    have := Complex.abs_im_le_norm (s2 - 1)
    rw [Complex.sub_im, hs2im, Complex.one_im, sub_zero, abs_mul] at this; norm_num at this; linarith
  have hn2 : ‖s2‖ ≤ 11/10 + 2 * |γ| := by
    rw [hs2]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul]; norm_num
  have hz2 : ‖riemannZeta s2‖ ≤ 3 * |γ| := by
    have a : 1 / ‖s2 - 1‖ ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [hs2re] at hg
    have b : ‖s2‖ / (11/10) ≤ (11/10 + 2 * |γ|) / (11/10) := by gcongr
    have c : (11/10 + 2 * |γ|) / (11/10) = 1 + 20/11 * |γ| := by field_simp; ring
    linarith
  set x := ‖riemannZeta ((11/10:ℂ) + (γ:ℂ) * Complex.I)‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have h4 : 1 / 1331 ≤ x ^ 4 * (3 * |γ|) := by
    have : ((11/10 - 1) / (11/10) : ℝ) ^ 3 = 1/1331 := by norm_num
    rw [this] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left hz2 (by positivity))
  by_contra hc
  push_neg at hc
  have ha : 1 / (3993 * |γ|) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hx1 : x ≤ 1 := by linarith
  have hx4 : x ^ 4 ≤ x := by
    have : x ^ 4 = x * x ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_right hx0 (pow_le_one₀ hx0 hx1)
  have : x ^ 4 * (3 * |γ|) < 1 / 1331 := by
    calc x ^ 4 * (3 * |γ|) ≤ x * (3 * |γ|) := by gcongr
      _ < 1 / (3993 * |γ|) * (3 * |γ|) := by gcongr
      _ = 1 / 1331 := by field_simp; ring
  linarith

lemma gz_disk_bound_rc (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((11/10:ℂ) + (γ:ℂ) * Complex.I) (21/20),
      ‖gz w‖ ≤ Real.exp (Real.log (625000 * |γ| ^ 2)) * ‖gz ((11/10:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (11/10:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 11/10 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 19/20 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 3 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 11/10 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith
  have hwm1 : 19/20 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ 3 * |γ| := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 52 * |γ| := by
    have a : 1 / ‖w - 1‖ ≤ 20/19 := by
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
  have hgs0 : |γ| * (1 / (3993 * |γ|)) ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (zeta_eleven_tenths_lower γ hγ) (by positivity) (norm_nonneg _)
  have hgs0' : 1 / 3993 ≤ ‖gz s0‖ := by
    have : |γ| * (1 / (3993 * |γ|)) = 1 / 3993 := by field_simp
    linarith
  calc ‖gz w‖ ≤ 3 * |γ| * (52 * |γ|) := hg
    _ ≤ 625000 * |γ| ^ 2 * (1 / 3993) := by nlinarith
    _ ≤ 625000 * |γ| ^ 2 * ‖gz s0‖ := by gcongr

lemma log_bounds_rc (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ 0 ≤ Real.log (625000 * |γ| ^ 2) ∧
      Real.log (625000 * |γ| ^ 2) + 1 ≤ 24 * Real.log |γ| := by
  have hl2' : 693/1000 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  have hγ0 : 0 < |γ| := by linarith
  refine ⟨by linarith, Real.log_nonneg (by nlinarith), ?_⟩
  have h13 : Real.log 625000 < 14 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 14]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast; linarith

lemma gz_disk_bound_real_rc :
    ∀ w ∈ Metric.closedBall (11/10:ℂ) (21/20),
      ‖gz w‖ ≤ Real.exp (Real.log 52) * ‖gz (11/10:ℂ)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Real.exp_log (by norm_num)]
  have hs01 : (11/10:ℂ) ≠ 1 := by norm_num
  have hg0 : 1 ≤ ‖gz (11/10:ℂ)‖ := by
    rw [gz_of_ne hs01, norm_mul]
    have hb := (QL.zeta_real_bounds (σ := 11/10) (by norm_num)).1
    have e : ((11/10:ℝ):ℂ) = (11/10:ℂ) := by push_cast; ring
    rw [e] at hb
    have h1 : (10:ℝ) ≤ ‖riemannZeta (11/10:ℂ)‖ :=
      le_trans (by norm_num at hb ⊢; linarith) (Complex.re_le_norm _)
    have h2 : ‖(11/10:ℂ) - 1‖ = 1/10 := by norm_num
    rw [h2]; linarith
  have hre := Complex.abs_re_le_norm (w - 11/10)
  have hre' : (w - 11/10).re = w.re - 11/10 := by simp
  rw [hre'] at hre
  have hwre1 : 1/20 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hnw : ‖w‖ ≤ 43/20 := by
    have := norm_add_le (11/10:ℂ) (w - 11/10)
    simp only [add_sub_cancel] at this
    have h32 : ‖(11/10:ℂ)‖ = 11/10 := by norm_num
    linarith
  have hwm1' : ‖w - 1‖ ≤ 23/20 := by
    have := norm_add_le ((1/10:ℂ)) (w - 11/10)
    have e : (1/10:ℂ) + (w - 11/10) = w - 1 := by ring
    rw [e] at this
    have h12 : ‖(1/10:ℂ)‖ = 1/10 := by norm_num
    linarith
  by_cases hw1 : w = 1
  · rw [hw1, gz_one, norm_one]; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hn1 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  have hg : ‖gz w‖ ≤ 1 + ‖w - 1‖ * (1 + ‖w‖ / w.re) := by
    rw [gz_of_ne hw1, norm_mul]
    have : ‖w - 1‖ * (1 / ‖w - 1‖) = 1 := by field_simp
    nlinarith
  have hq : ‖w‖ / w.re ≤ 43 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have : ‖w - 1‖ * (1 + ‖w‖ / w.re) ≤ 23/20 * 44 :=
    mul_le_mul hwm1' (by linarith) (by positivity) (by norm_num)
  nlinarith

theorem zetaHyp1_rc : ∀ σ : ℝ, 1 < σ → σ ≤ 6/5 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + 25 * (Real.log 52 + 1) := by
  intro σ hσ1 hσ2
  set z : ℂ := (σ:ℂ) with hz
  have hs01 : (11/10:ℂ) ≠ 1 := by norm_num
  have hgs0 : gz (11/10:ℂ) ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    norm_num
  have hM0 : (0:ℝ) ≤ Real.log 52 := Real.log_nonneg (by norm_num)
  have hzd : ‖z - 11/10‖ ≤ 1/10 := by
    have : z - 11/10 = ((σ - 11/10 : ℝ) : ℂ) := by rw [hz]; push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall (11/10:ℂ) (1/2), gz w = 0 → w.re < z.re := by
    intro w hw hw0
    obtain ⟨hw1, hzw⟩ := gz_zero hw0
    exfalso
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre := Complex.abs_re_le_norm (w - 11/10)
    have him := Complex.abs_im_le_norm (w - 11/10)
    have hre' : (w - 11/10).re = w.re - 11/10 := by simp
    have him' : (w - 11/10).im = w.im := by simp
    rw [hre'] at hre; rw [him'] at him
    have hwr : 3/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hwi : |w.im| ≤ 7/10 := by linarith
    rcases lt_or_ge w.re 1 with hl | hg
    · exact KK.core_zero_free_35_710 w hwr hl hwi hzw
    · exact riemannZeta_ne_zero_of_one_le_re hg hzw
  obtain ⟨hA, -⟩ := landau_entire (r1 := 1/10) (r2 := 1/2) (R := 21/20) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 gz_disk_bound_real_rc hzd hzeros
  have hconst : (8 * (Real.log 52 + 1) * (1/2) / (1/2 - 1/10) ^ 2 : ℝ)
      = 25 * (Real.log 52 + 1) := by norm_num; ring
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

lemma zeta_landau_core_rc : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 6/5 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ (979200 / 1681 + 1) * Real.log |γ| ∧
    ∀ β : ℝ, |11/10 - β| ≤ 51/100 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ (979200 / 1681 + 1) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (11/10:ℂ) + (γ:ℂ) * Complex.I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * Complex.I with hz
  obtain ⟨hl2, hM0, hlM⟩ := log_bounds_rc γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hgs0 : gz s0 ≠ 0 := by
    rw [gz_of_ne hs01]
    refine mul_ne_zero (sub_ne_zero.mpr hs01) (riemannZeta_ne_zero_of_one_le_re ?_)
    simp [hs0]; norm_num
  have hzs : z - s0 = ((σ - 11/10 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1/10 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (51/100), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := landau_entire (r1 := 1/10) (r2 := 51/100) (R := 21/20) (by norm_num) (by norm_num)
    (by norm_num) gz_differentiable hgs0 hM0 (gz_disk_bound_rc γ hγ) hzd hzeros
  have hconst : (8 * (Real.log (625000 * |γ| ^ 2) + 1) * (51/100) / (51/100 - 1/10) ^ 2 : ℝ)
      = 40800 / 1681 * (Real.log (625000 * |γ| ^ 2) + 1) := by norm_num; ring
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
  have hKM : 40800 / 1681 * (Real.log (625000 * |γ| ^ 2) + 1) ≤ 979200 / 1681 * Real.log |γ| := by
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * Complex.I with hρ
    have hρs : ρ - s0 = ((β - 11/10 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (51/100) := by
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

theorem zetaHyp3_rc : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 6/5 → β < σ →
    riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
      ≤ ((979200 / 1681 + 1) + 5) * Real.log |γ| - 1 / (σ - β) := by
  intro γ hγ σ β h1 h2 hβσ hβz
  obtain ⟨hl2, _, _⟩ := log_bounds_rc γ hγ
  obtain ⟨hA, hB⟩ := zeta_landau_core_rc γ hγ σ h1 h2
  by_cases hβ : |11/10 - β| ≤ 51/100
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 5 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 59/100 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5/2 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

theorem zeta_zero_free_explicit_of_65 (C1 C3 C4 : ℝ) (hC4 : 4 ≤ |C4|)
    (h1 : ∀ σ : ℝ, 1 < σ → σ ≤ 6/5 →
      (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1)
    (h3 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 6/5 → β < σ →
      riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C3 * Real.log |γ| - 1 / (σ - β))
    (h4 : ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 6/5 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
        ≤ C4 * Real.log |γ|) :
    ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / (14 * (6 * |C1| + 4 * |C3| + 2 * |C4| + 1))) / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK9 : 9 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; linarith
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  intro β t ht hβ hz
  have hlog2 : (1:ℝ)/2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) ht
  set L := Real.log |t| with hL
  have hLpos : 0 < L := by linarith
  by_cases hb1 : 1 ≤ β
  · exact riemannZeta_ne_zero_of_one_le_re (s := (β:ℂ) + (t:ℂ) * Complex.I) (by simpa using hb1) hz
  push Not at hb1
  set a : ℝ := 1 / (2 * K * L) with ha
  have hapos : 0 < a := by positivity
  have hKL : 0 < K * L := by positivity
  have hσ1 : 1 < 1 + a := by linarith
  have hale : a ≤ 1/5 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 6/5 := by linarith
  have hβσ : β < σ := by linarith
  have e3 := logderiv_341 (σ := σ) (by linarith) t
  have hA := h1 σ (by linarith) hσ2
  have hB := h3 t ht σ β (by linarith) hσ2 hβσ hz
  have ht2 : 2 ≤ |2 * t| := by rw [abs_mul]; norm_num; linarith
  have hD := h4 (2*t) ht2 σ (by linarith) hσ2
  have hlog2t : Real.log |2 * t| ≤ 2 * L := by
    rw [abs_mul, Real.log_mul (by norm_num) (by positivity)]
    have : |(2:ℝ)| = 2 := by norm_num
    rw [this]; linarith
  have hsub : σ - 1 = a := by rw [hσ]; ring
  have hinv : 1 / (σ - 1) = 2 * K * L := by rw [hsub, ha]; field_simp
  rw [hinv] at hA
  have hd : 0 < σ - β := by linarith
  have hC1 : C1 ≤ 2 * |C1| * L := by
    have := le_abs_self C1; have := abs_nonneg C1; nlinarith
  have hC3 : C3 * L ≤ |C3| * L := mul_le_mul_of_nonneg_right (le_abs_self C3) hLpos.le
  have hC4' : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
    calc C4 * Real.log |2 * t| ≤ |C4| * Real.log |2 * t| :=
          mul_le_mul_of_nonneg_right (le_abs_self C4) (by linarith [Real.log_nonneg (show (1:ℝ) ≤ |2*t| by linarith)])
      _ ≤ |C4| * (2 * L) := mul_le_mul_of_nonneg_left hlog2t (abs_nonneg _)
  have hKe : K * L = 6 * |C1| * L + 4 * |C3| * L + 2 * |C4| * L + L := by rw [hK]; ring
  have hq : 4 * (1 / (σ - β)) ≤ 7 * K * L := by nlinarith
  have hqd : 4 ≤ 7 * K * L * (σ - β) := by
    have h1' : (1 / (σ - β)) * (σ - β) = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right hq hd.le]
  have hx : 1 / (14 * K) / L = 1 / (14 * K * L) := by field_simp
  rw [hx] at hβ
  have hlt : σ - β < 4 / (7 * K * L) := by
    have : 4 / (7 * K * L) = 1 / (2 * K * L) + 1 / (14 * K * L) := by field_simp; norm_num
    rw [this]; linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  nlinarith

theorem zeta_zero_free_region_rc :
    ∀ σ t : ℝ, 2 ≤ |t| →
      1 - (1 / (14 * (6 * |25 * (Real.log 52 + 1)| + 4 * |((979200 / 1681 + 1) + 5 : ℝ)|
        + 2 * |(979200 / 1681 + 1 : ℝ)| + 1))) / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_explicit_of_65 _ _ _ (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    zetaHyp1_rc zetaHyp3_rc (fun γ hγ σ h1 h2 => (zeta_landau_core_rc γ hγ σ h1 h2).1)

/-- c = 1/60000 (was 1/353458). -/
theorem dvp_explicit_rc : ∀ σ t : ℝ, 2 ≤ |t| → 1 - (1 / 60000) / Real.log |t| < σ →
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  intro σ t ht hσ
  apply zeta_zero_free_region_rc σ t ht
  have hl52 : Real.log 52 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 4]
  have hl0 : 0 ≤ Real.log 52 := Real.log_nonneg (by norm_num)
  have hL : 0 < Real.log |t| := Real.log_pos (by linarith)
  have e1 : |25 * (Real.log 52 + 1)| = 25 * (Real.log 52 + 1) := abs_of_nonneg (by positivity)
  have e2 : |((979200 / 1681 + 1) + 5 : ℝ)| = (979200 / 1681 + 1) + 5 := abs_of_nonneg (by norm_num)
  have e3 : |(979200 / 1681 + 1 : ℝ)| = 979200 / 1681 + 1 := abs_of_nonneg (by norm_num)
  rw [e1, e2, e3]
  have hK : 14 * (6 * (25 * (Real.log 52 + 1)) + 4 * ((979200 / 1681 + 1) + 5) + 2 * (979200 / 1681 + 1) + 1)
      ≤ 60000 := by nlinarith
  have hKp : 0 < 14 * (6 * (25 * (Real.log 52 + 1)) + 4 * ((979200 / 1681 + 1) + 5) + 2 * (979200 / 1681 + 1) + 1) := by
    positivity
  have : 1 / 60000 ≤ 1 / (14 * (6 * (25 * (Real.log 52 + 1)) + 4 * ((979200 / 1681 + 1) + 5)
      + 2 * (979200 / 1681 + 1) + 1)) := one_div_le_one_div_of_le hKp hK
  have : (1 / 60000) / Real.log |t| ≤ (1 / (14 * (6 * (25 * (Real.log 52 + 1)) + 4 * ((979200 / 1681 + 1) + 5)
      + 2 * (979200 / 1681 + 1) + 1))) / Real.log |t| := div_le_div_of_nonneg_right this hL.le
  linarith

#print axioms zeta_zero_free_region_rc
#print axioms dvp_explicit_rc
