import Mathlib

open Complex

/-- the constant: ∑ over ℤ of exp(-π n² + π n) -/
noncomputable def hyC : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)

lemma hy_term_norm_one (n : ℤ) :
    ‖jacobiTheta₂_term n (-I/2) I‖ = Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  ring

lemma hy_summable_C : Summable (fun n : ℤ => Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n)) := by
  have h : Summable (fun n : ℤ => jacobiTheta₂_term n (-I/2) I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have h2 := summable_norm_iff.mpr h
  simpa [hy_term_norm_one] using h2

lemma hy_int_nonneg (n : ℤ) : (0:ℝ) ≤ (n:ℝ)^2 - n := by
  have : (0:ℤ) ≤ n^2 - n := by nlinarith [sq_nonneg (n:ℤ), sq_nonneg (n-1)]
  rcases le_or_gt n 0 with h | h
  · have h0 : (n:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith [sq_nonneg (n:ℝ)]
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast h
    nlinarith

lemma hy_term_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℤ) :
    ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him1 : (I / (δ:ℂ)).im = 1/δ := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp
  have him2 : (-I / (2*(δ:ℂ))).im = -(1/(2*δ)) := by
    rw [show -I / (2*(δ:ℂ)) = ((-(1/(2*δ)) : ℝ) : ℂ) * I by push_cast; ring]
    simp
  rw [him1, him2]
  have hn := hy_int_nonneg n
  have hinv : 1 ≤ 1/δ := by rw [le_div_iff₀ hδ]; linarith
  have e : -Real.pi * (n:ℝ)^2 * (1/δ) - 2 * Real.pi * n * (-(1/(2*δ)))
      = -(Real.pi * ((n:ℝ)^2 - n)) * (1/δ) := by field_simp; ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

lemma hy_theta_dual_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (-I / (2*δ)) (I / δ)‖ ≤ hyC := by
  have him : 0 < (I / (δ:ℂ)).im := by
    rw [show I / (δ:ℂ) = ((1/δ : ℝ) : ℂ) * I by push_cast; ring]
    simp; positivity
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n (-I / (2*δ)) (I / δ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr him
  rw [jacobiTheta₂]
  calc ‖∑' n : ℤ, jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖
      ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / (2*δ)) (I / δ)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
    _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound δ hδ hδ1 n)
        (summable_norm_iff.mpr hs) hy_summable_C

/-- Theta boundary behaviour at the cusp 1: the alternating theta sum
    θ₂(1/2, iδ) = ∑ (-1)^n e^{-π n² δ} is O(δ^{-1/2} e^{-π/(4δ)}). -/
theorem hy_theta_half_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (1/2) (I * δ)‖ ≤ hyC * Real.exp (-Real.pi / (4*δ)) / Real.sqrt δ := by
  have hδc : (δ:ℂ) ≠ 0 := ofReal_ne_zero.mpr hδ.ne'
  rw [jacobiTheta₂_functional_equation]
  have e1 : -I * (I * (δ:ℂ)) = (δ:ℂ) := by
    have : -I * (I * (δ:ℂ)) = -(I*I) * δ := by ring
    rw [this, I_mul_I]; ring
  have e2 : (1/2:ℂ) / (I * δ) = -I / (2*δ) := by
    field_simp
    ring_nf
    rw [I_sq]; ring
  have e3 : (-1:ℂ) / (I * δ) = I / δ := by
    field_simp
    ring_nf
    rw [I_sq]
  have e4 : -(Real.pi:ℂ) * I * (1/2)^2 / (I * δ) = ((-Real.pi / (4*δ) : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [e1, e2, e3, e4]
  have hsq : ‖(δ:ℂ) ^ (1/2:ℂ)‖ = Real.sqrt δ := by
    rw [norm_cpow_eq_rpow_re_of_pos hδ]
    simp [Real.sqrt_eq_rpow]
  rw [norm_mul, norm_mul, norm_div, norm_one, hsq, norm_exp_ofReal]
  have hb := hy_theta_dual_bound δ hδ hδ1
  have hsp : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hE := Real.exp_pos (-Real.pi / (4*δ))
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hsp]
  nlinarith [norm_nonneg (jacobiTheta₂ (-I / (2*δ)) (I / δ))]



/-! ## G1/G2: theta at the cusp, general σ in the upper half-plane -/

lemma hy_term_shift (n : ℤ) (τ : ℂ) :
    jacobiTheta₂_term n 0 τ = jacobiTheta₂_term n (1/2) (τ + 1) := by
  unfold jacobiTheta₂_term
  have h : ∃ k : ℤ, (n:ℤ)^2 + n = 2 * k := by
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨n * k + k, by subst hk; ring⟩
    · exact ⟨n * (k + 1), by subst hk; ring⟩
  obtain ⟨k, hk⟩ := h
  have hk' : ((n:ℂ))^2 + n = 2 * k := by exact_mod_cast hk
  have : 2 * ↑Real.pi * I * (n:ℂ) * (1/2) + ↑Real.pi * I * (n:ℂ)^2 * (τ + 1)
      = (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ) + (k:ℂ) * (2 * ↑Real.pi * I) := by
    linear_combination (↑Real.pi * I) * hk'
  rw [this, Complex.exp_add (2 * ↑Real.pi * I * (n:ℂ) * 0 + ↑Real.pi * I * (n:ℂ)^2 * τ),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hy_theta_shift (τ : ℂ) : jacobiTheta₂ 0 τ = jacobiTheta₂ (1/2) (τ + 1) := by
  unfold jacobiTheta₂
  exact tsum_congr (fun n => hy_term_shift n τ)

lemma hy_term_bound_gen (σ : ℂ) (Y : ℝ) (hY : Y = (-1/σ).im) (hY1 : 1 ≤ Y) (n : ℤ) :
    ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ ≤ Real.exp (-Real.pi * (n:ℝ)^2 + Real.pi * n) := by
  rw [norm_jacobiTheta₂_term]
  apply Real.exp_le_exp.mpr
  have him2 : ((1/2) / σ).im = -(Y/2) := by
    rw [hY, show (1/2:ℂ)/σ = -(1/2) * (-1/σ) by ring]
    simp <;> ring
  rw [← hY, him2]
  have hn := hy_int_nonneg n
  have e : -Real.pi * (n:ℝ)^2 * Y - 2 * Real.pi * n * (-(Y/2))
      = -(Real.pi * ((n:ℝ)^2 - n)) * Y := by ring
  rw [e]
  have hp : 0 ≤ Real.pi * ((n:ℝ)^2 - n) := mul_nonneg Real.pi_pos.le hn
  nlinarith

theorem hy_theta_half_gen (σ : ℂ) (hσ : 0 < σ.im) (hY1 : 1 ≤ (-1/σ).im) :
    ‖jacobiTheta₂ (1/2) σ‖ ≤ hyC * Real.exp (-(Real.pi/4) * (-1/σ).im) / ‖-I * σ‖ ^ (1/2:ℝ) := by
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; simp at hσ
  rw [jacobiTheta₂_functional_equation]
  have hs : Summable (fun n : ℤ => jacobiTheta₂_term n ((1/2) / σ) (-1/σ)) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by linarith)
  have hb : ‖jacobiTheta₂ ((1/2) / σ) (-1/σ)‖ ≤ hyC := by
    rw [jacobiTheta₂]
    calc ‖∑' n : ℤ, jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖
        ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n ((1/2) / σ) (-1/σ)‖ :=
          norm_tsum_le_tsum_norm (summable_norm_iff.mpr hs)
      _ ≤ hyC := Summable.tsum_le_tsum (fun n => hy_term_bound_gen σ _ rfl hY1 n)
          (summable_norm_iff.mpr hs) hy_summable_C
  have hE : ‖Complex.exp (-↑Real.pi * I * (1/2) ^ 2 / σ)‖ = Real.exp (-(Real.pi/4) * (-1/σ).im) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show -↑Real.pi * I * (1/2:ℂ) ^ 2 / σ = ((Real.pi/4 : ℝ) : ℂ) * (I * (-1/σ)) by
      push_cast; field_simp; ring]
    rw [Complex.re_ofReal_mul]
    simp
  have hnz : (-I * σ) ≠ 0 := mul_ne_zero (by simp) hσ0
  have hpow : ‖(-I * σ) ^ (1/2:ℂ)‖ = ‖-I * σ‖ ^ (1/2:ℝ) := by
    have hre : (0:ℝ) < (-I * σ).re := by simp; exact hσ
    rw [Complex.norm_cpow_of_ne_zero hnz]
    have harg : |(-I * σ).arg| < Real.pi / 2 := by
      rw [Complex.abs_arg_lt_pi_div_two_iff]; left; exact hre
    simp
  rw [norm_mul, norm_mul, norm_div, norm_one, hpow, hE]
  have hp : 0 < ‖-I * σ‖ ^ (1/2:ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hnz) _
  have hE0 := Real.exp_pos (-(Real.pi/4) * (-1/σ).im)
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  nlinarith [norm_nonneg (jacobiTheta₂ ((1/2) / σ) (-1/σ))]



/-! ## G3: geometry of σ(z) = I e^{2z} + 1 near the boundary point z = iπ/4 -/

noncomputable def hySig (z : ℂ) : ℂ := I * Complex.exp (2 * z) + 1

lemma hySig_eq (δ : ℝ) (w : ℂ) :
    hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = 1 - Complex.exp (-2 * I * δ + 2 * w) := by
  unfold hySig
  have h : 2 * (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w) = ((Real.pi/2 : ℝ) : ℂ) * I + (-2 * I * δ + 2 * w) := by
    push_cast; ring
  rw [h, Complex.exp_add]
  have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ) * I) = I := by
    rw [show ((Real.pi/2 : ℝ) : ℂ) * I = (Real.pi/2 : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I]
    rw [show (Real.pi/2 : ℂ) = ((Real.pi/2 : ℝ) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hI]
  have : I * (I * Complex.exp (-2 * I * δ + 2 * w)) = -(Complex.exp (-2 * I * δ + 2 * w)) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [this]; ring

theorem hySig_bounds (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1/32) (w : ℂ) (hw : ‖w‖ ≤ δ/2) :
    δ/2 ≤ (hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)).im ∧
    ‖hySig (I * ((Real.pi/4 - δ : ℝ) : ℂ) + w)‖ ≤ 4 * δ := by
  rw [hySig_eq]
  set ζ : ℂ := -2 * I * δ + 2 * w with hζ
  have hζn : ‖ζ‖ ≤ 3 * δ := by
    calc ‖ζ‖ ≤ ‖-2 * I * (δ:ℂ)‖ + ‖2 * w‖ := norm_add_le _ _
      _ = 2 * δ + 2 * ‖w‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg]; simp [abs_of_pos hδ]
      _ ≤ 3 * δ := by linarith
  have hζ1 : ‖ζ‖ ≤ 1 := by linarith
  have hE := Complex.norm_exp_sub_one_sub_id_le hζ1
  set E := Complex.exp ζ - 1 - ζ with hEdef
  have hσ : 1 - Complex.exp ζ = -ζ - E := by rw [hEdef]; ring
  rw [hσ]
  have hEn : ‖E‖ ≤ 9 * δ^2 := by
    calc ‖E‖ ≤ ‖ζ‖^2 := hE
      _ ≤ (3*δ)^2 := by gcongr
      _ = 9 * δ^2 := by ring
  constructor
  · have hEim : E.im ≤ 9 * δ^2 := (Complex.im_le_norm E).trans hEn
    have hwim : w.im ≤ δ/2 := (Complex.im_le_norm w).trans hw
    have hzim : ζ.im = -2 * δ + 2 * w.im := by rw [hζ]; simp
    have : (-ζ - E).im = 2 * δ - 2 * w.im - E.im := by simp [hzim]; ring
    rw [this]
    nlinarith
  · calc ‖-ζ - E‖ ≤ ‖-ζ‖ + ‖E‖ := norm_sub_le _ _
      _ ≤ 3 * δ + 9 * δ^2 := by rw [norm_neg]; linarith
      _ ≤ 4 * δ := by nlinarith

theorem hySig_Y (σ : ℂ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ/2 ≤ σ.im) (h2 : ‖σ‖ ≤ 4 * δ) :
    1 / (32 * δ) ≤ (-1/σ).im := by
  have hpos : 0 < σ.im := by linarith
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  have hn : 0 < ‖σ‖ := norm_pos_iff.mpr hσ0
  have e : (-1/σ).im = σ.im / ‖σ‖^2 := by
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, Complex.normSq_eq_norm_sq]
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ‖σ‖^2 ≤ 16 * δ^2 := by nlinarith [norm_nonneg σ]
  nlinarith

#print axioms hySig_bounds
#print axioms hySig_Y
