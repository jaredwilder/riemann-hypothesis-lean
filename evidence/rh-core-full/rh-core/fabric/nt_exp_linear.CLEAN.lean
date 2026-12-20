import Mathlib
open Complex

/-- Zero-free Landau lemma (center 0): a nonvanishing analytic f on a disk with
  ‖f‖ ≤ e^M ‖f 0‖ has ‖f'/f‖ ≤ 8 (M+1) R/(R-r)^2 on the smaller disk. -/
theorem landau_zero_free_0 {f : ℂ → ℂ} {R r M : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hne : ∀ w ∈ Metric.ball (0:ℂ) R, f w ≠ 0)
    (hM : 0 ≤ M) (hb : ∀ w ∈ Metric.ball (0:ℂ) R, ‖f w‖ ≤ Real.exp M * ‖f 0‖)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖deriv f z / f z‖ ≤ 8 * (M + 1) * R / (R - r) ^ 2 := by
  set D := Metric.ball (0:ℂ) R with hD
  have hR : 0 < R := by linarith
  have h0D : (0:ℂ) ∈ D := Metric.mem_ball_self hR
  have hDo : IsOpen D := Metric.isOpen_ball
  have hd : DifferentiableOn ℂ (fun w => deriv f w / f w) D :=
    (hf.deriv hDo).div hf hne
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  set L : ℂ → ℂ := fun w => g w - g 0 with hL
  have hLd : ∀ w ∈ D, HasDerivAt L (deriv f w / f w) w := fun w hw => (hg w hw).sub_const _
  have hLdiff : DifferentiableOn ℂ L D := fun w hw => (hLd w hw).differentiableAt.differentiableWithinAt
  have hL0 : L 0 = 0 := by simp [hL]
  -- f = f 0 * exp L
  have hQ : ∀ w ∈ D, f w * Complex.exp (-L w) = f 0 * Complex.exp (-L 0) := by
    intro w hw
    have hfd : ∀ u ∈ D, HasDerivAt f (deriv f u) u := fun u hu =>
      (hf.differentiableAt (hDo.mem_nhds hu)).hasDerivAt
    have hQd : ∀ u ∈ D, HasDerivAt (fun u => f u * Complex.exp (-L u)) 0 u := by
      intro u hu
      have h1 := (hfd u hu).mul ((hLd u hu).neg.cexp)
      convert h1 using 1
      field_simp [hne u hu]
      ring
    refine hDo.is_const_of_deriv_eq_zero (convex_ball 0 R).isPreconnected
      (fun u hu => (hQd u hu).differentiableAt.differentiableWithinAt) (fun u hu => ?_) hw h0D
    exact (hQd u hu).deriv
  have hfe : ∀ w ∈ D, f w = f 0 * Complex.exp (L w) := by
    intro w hw
    have := hQ w hw
    rw [hL0, neg_zero, Complex.exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← Complex.exp_add]; simp
  have hf0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hne 0 h0D)
  have hre : ∀ w ∈ D, (L w).re ≤ M + 1 := by
    intro w hw
    have h1 := hb w hw
    rw [hfe w hw, norm_mul, Complex.norm_exp, mul_comm] at h1
    have h2 : Real.exp (L w).re ≤ Real.exp M := le_of_mul_le_mul_right h1 hf0
    rw [Real.exp_le_exp] at h2; linarith
  have hBC : ∀ u ∈ D, ‖L u‖ ≤ 2 * (M + 1) * ‖u‖ / (R - ‖u‖) := by
    intro u hu
    have := borelCaratheodory (by linarith : 0 < M + 1) hLdiff hre hR hu
    rw [hL0, norm_zero, zero_mul, zero_div, add_zero] at this
    exact this
  set ρ := (R - r) / 2 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hzD : z ∈ D := by rw [hD, Metric.mem_ball, dist_zero_right]; linarith
  have hsub : Metric.closedBall z ρ ⊆ D := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [hD, Metric.mem_ball, dist_zero_right]
    have := norm_le_insert' u z
    have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
      have := norm_add_le z (u - z); simpa using this
    rw [hρ] at hu; linarith
  have hdc : DiffContOnCl ℂ L (Metric.ball z ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hρ0.ne']
    exact hLdiff.mono hsub
  have hsph : ∀ u ∈ Metric.sphere z ρ, ‖L u‖ ≤ 4 * (M + 1) * R / (R - r) := by
    intro u hu
    have huD := hsub (Metric.sphere_subset_closedBall hu)
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hun : ‖u‖ ≤ (R + r) / 2 := by
      have : ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by
        have := norm_add_le z (u - z); simpa using this
      rw [hρ] at hu; linarith
    refine (hBC u huD).trans ?_
    have hden : (R - r) / 2 ≤ R - ‖u‖ := by linarith
    have hpos : 0 < (R - r) / 2 := by linarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have hM1 : 0 ≤ M + 1 := by linarith
    have hu1 : ‖u‖ ≤ R := by linarith
    have : 2 * (M + 1) * ‖u‖ * (R - r) ≤ 2 * (M + 1) * R * (R - r) := by
      have : 0 ≤ R - r := by linarith
      gcongr
    have : 2 * (M + 1) * R * (R - r) ≤ 4 * (M + 1) * R * (R - ‖u‖) := by
      have : 0 ≤ (M + 1) * R := by positivity
      nlinarith
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hdc hsph
  rw [(hLd z hzD).deriv] at hC
  refine hC.trans (le_of_eq ?_)
  rw [hρ]; field_simp; ring


/-- An entire zero-free function of growth exp(B |w| log |w|) is exp(linear). -/
theorem nt_exp_linear {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hne : ∀ w, F w ≠ 0)
    {K B : ℝ} (hK : 0 < K) (hB : 0 ≤ B)
    (hb : ∀ w, ‖F w‖ ≤ K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5)))) :
    ∃ a : ℂ, ∀ z, F z = F 0 * Complex.exp (a * z) := by
  set L : ℂ → ℂ := fun z => deriv F z / F z with hL
  have hF0 : 0 < ‖F 0‖ := norm_pos_iff.mpr (hne 0)
  set A : ℝ := |Real.log (K / ‖F 0‖)| with hA
  have hA0 : 0 ≤ A := abs_nonneg _
  have hP : ∀ t u : ℝ, 0 ≤ t → t ≤ u → (t + 5) * Real.log (t + 5) ≤ (u + 5) * Real.log (u + 5) := by
    intro t u ht htu
    exact mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  have hLb : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R / 2 →
      ‖L z‖ ≤ 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R := by
    intro R hR z hz
    set M := A + B * ((R + 5) * Real.log (R + 5)) with hM
    have hPR : 0 ≤ (R + 5) * Real.log (R + 5) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have hball : ∀ w ∈ Metric.ball (0:ℂ) R, ‖F w‖ ≤ Real.exp M * ‖F 0‖ := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      calc ‖F w‖ ≤ K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := hb w
        _ ≤ K * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (hP _ _ (norm_nonneg _) hw.le) hB)) hK.le
        _ = Real.exp (Real.log (K / ‖F 0‖)) * ‖F 0‖ * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            rw [Real.exp_log (by positivity)]; field_simp
        _ ≤ Real.exp A * ‖F 0‖ * Real.exp (B * ((R + 5) * Real.log (R + 5))) := by
            gcongr; exact le_abs_self _
        _ = Real.exp M * ‖F 0‖ := by rw [hM, Real.exp_add]; ring
    have key := landau_zero_free_0 (f := F) (R := R) (r := R / 2) (M := M) (by linarith)
      (by linarith) hF.differentiableOn (fun w _ => hne w) hM0 hball hz
    have e : 8 * (M + 1) * R / (R - R / 2) ^ 2 = 32 * (M + 1) / R := by field_simp; ring
    rw [e] at key; exact key
  have hdF : Differentiable ℂ (deriv F) :=
    differentiableOn_univ.mp ((hF.differentiableOn (s := Set.univ)).deriv isOpen_univ)
  have hLd : Differentiable ℂ L := hdF.div hF hne
  have hL' : ∀ z, deriv L z = 0 := by
    intro z0
    by_contra hc
    have hd : 0 < ‖deriv L z0‖ := norm_pos_iff.mpr hc
    set C : ℝ := 32 * (A + 1 + 18 * B) with hC
    have hC0 : 0 ≤ C := by rw [hC]; positivity
    set s : ℝ := max (‖z0‖ + 5) (C / ‖deriv L z0‖ + 1) with hs
    have hs1 : ‖z0‖ + 5 ≤ s := le_max_left _ _
    have hs2 : C / ‖deriv L z0‖ + 1 ≤ s := le_max_right _ _
    have hz0 := norm_nonneg z0
    have hs0 : 1 ≤ s := by linarith
    have hCs : C < ‖deriv L z0‖ * s := by
      have : C = ‖deriv L z0‖ * (C / ‖deriv L z0‖) := by field_simp
      nlinarith
    set ρ : ℝ := s ^ 2 with hρ
    have hρ0 : 0 < ρ := by positivity
    set R : ℝ := 2 * (‖z0‖ + ρ) with hR
    have hR1 : 1 ≤ R := by nlinarith
    have hsph : ∀ w ∈ Metric.sphere z0 ρ,
        ‖L w‖ ≤ 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R := by
      intro w hw
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      apply hLb R hR1
      have : ‖w‖ ≤ ‖z0‖ + ‖w - z0‖ := by
        have := norm_add_le z0 (w - z0); simpa using this
      rw [hR]; linarith
    have hCa := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ0 hLd.diffContOnCl hsph
    have hlog : Real.log (R + 5) ≤ 3 * s := by
      have h1 : R + 5 ≤ 4 * s ^ 2 := by rw [hR, hρ]; nlinarith
      have h2 : Real.log (R + 5) ≤ Real.log (4 * s ^ 2) := Real.log_le_log (by linarith) h1
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have h4 := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < s)
      push_cast at h2; linarith
    have hl0 : 0 ≤ Real.log (R + 5) := Real.log_nonneg (by linarith)
    have hPR : (R + 5) * Real.log (R + 5) ≤ 6 * R * (3 * s) :=
      mul_le_mul (by linarith) hlog hl0 (by linarith)
    have hinner : 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) ≤ C * R * s := by
      have f1 : (A + 1) * 1 ≤ (A + 1) * (R * s) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have f2 : B * ((R + 5) * Real.log (R + 5)) ≤ B * (6 * R * (3 * s)) :=
        mul_le_mul_of_nonneg_left hPR hB
      rw [hC]; nlinarith
    have hfin : 32 * (A + B * ((R + 5) * Real.log (R + 5)) + 1) / R / ρ ≤ C / s := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), hρ]
      have := mul_le_mul_of_nonneg_right hinner (by linarith : (0:ℝ) ≤ s)
      nlinarith
    have : ‖deriv L z0‖ ≤ C / s := hCa.trans hfin
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hLc : ∀ z, L z = L 0 := fun z => is_const_of_deriv_eq_zero hLd hL' z 0
  refine ⟨L 0, fun z => ?_⟩
  set a := L 0 with ha
  have hdF' : ∀ z, deriv F z = a * F z := by
    intro z
    have h2 : deriv F z / F z = a := hLc z
    rw [div_eq_iff (hne z)] at h2; exact h2
  have hG : ∀ z, HasDerivAt (fun x => F x * Complex.exp (-(a * x))) 0 z := by
    intro z
    have h1 := (hF z).hasDerivAt.mul (((hasDerivAt_id z).const_mul a).neg.cexp)
    convert h1 using 1
    rw [hdF' z]; simp; ring
  have hGc := is_const_of_deriv_eq_zero (fun z => (hG z).differentiableAt) (fun z => (hG z).deriv) z 0
  simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one] at hGc
  rw [← hGc, mul_assoc, ← Complex.exp_add]; simp

#print axioms nt_exp_linear
