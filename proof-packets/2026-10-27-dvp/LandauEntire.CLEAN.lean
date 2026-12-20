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


noncomputable def zprod (zs : List ℂ) (w : ℂ) : ℂ := (zs.map (fun ρ => w - ρ)).prod

lemma zprod_cons (a : ℂ) (zs : List ℂ) (w : ℂ) : zprod (a :: zs) w = (w - a) * zprod zs w := by
  simp [zprod]

lemma zprod_ne (zs : List ℂ) (z : ℂ) (hne : ∀ ρ ∈ zs, z ≠ ρ) : zprod zs z ≠ 0 := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (hne a (by simp))) (ih (fun ρ hρ => hne ρ (by simp [hρ])))

lemma zprod_norm_le (zs : List ℂ) (s0 w : ℂ) (c : ℝ) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c)
    (h2 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) : ‖zprod zs s0‖ ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, zprod_cons, norm_mul, norm_mul]
    exact mul_le_mul ((h1 a (by simp)).trans (h2 a (by simp)))
      (ih (fun ρ hρ => h1 ρ (by simp [hρ])) (fun ρ hρ => h2 ρ (by simp [hρ])))
      (norm_nonneg _) (norm_nonneg _)

lemma zprod_hasDeriv (zs : List ℂ) (h : ℂ → ℂ) (z : ℂ) (hd : HasDerivAt h (deriv h z) z)
    (hne : ∀ ρ ∈ zs, z ≠ ρ) (hz : h z ≠ 0) :
    HasDerivAt (fun w => zprod zs w * h w)
      (zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z)) z := by
  induction zs with
  | nil =>
    convert hd using 1
    · funext w; simp [zprod]
    · simp [zprod]; field_simp
  | cons a zs ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (hne a (by simp))
    have ih' := ih (fun ρ hρ => hne ρ (by simp [hρ]))
    have h1 := ((hasDerivAt_id z).sub_const a).mul ih'
    convert h1 using 1
    · funext w; simp [zprod_cons]; ring
    · simp only [zprod_cons, List.map_cons, List.sum_cons, id]
      field_simp
      ring

/-- Landau lemma for a factored function f = (∏ (w - ρ)) h, h zero-free on the inner disk. -/
theorem landau_factored {f h : ℂ → ℂ} {s0 : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 ≤ R) (zs : List ℂ) (hzs : ∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2)
    (hh : DifferentiableOn ℂ h (Metric.closedBall s0 R))
    (hhne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0)
    (hfac : ∀ w ∈ Metric.closedBall s0 R, f w = zprod zs w * h w)
    (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    {z : ℂ} (hz : ‖z - s0‖ ≤ r1) (hzne : ∀ ρ ∈ zs, z ≠ ρ) :
    ‖deriv f z / f z - (zs.map (fun ρ => 1 / (z - ρ))).sum‖ ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
  have hr2 : 0 < r2 := by linarith
  have hR : 0 < R := by linarith
  have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
  have hs0r2 : s0 ∈ Metric.closedBall s0 r2 := Metric.mem_closedBall_self hr2.le
  have hP0 : zprod zs s0 ≠ 0 := by
    intro h0; apply hf0; rw [hfac s0 hs0R, h0, zero_mul]
  have hhs0 : h s0 ≠ 0 := hhne s0 hs0r2
  have hhd : ∀ w ∈ Metric.ball s0 R, DifferentiableAt ℂ h w := fun w hw =>
    hh.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) Metric.ball_subset_closedBall)
  -- maximum modulus for h
  have hmax : ∀ w ∈ Metric.closedBall s0 R, ‖h w‖ ≤ Real.exp M * ‖h s0‖ := by
    intro w hw
    have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := by
      apply DifferentiableOn.diffContOnCl; rw [closure_ball s0 hR.ne']; exact hh
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
      (by rw [closure_ball s0 hR.ne']; exact hw)
    intro u hu
    rw [frontier_ball s0 hR.ne'] at hu
    have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hPle : ‖zprod zs s0‖ ≤ ‖zprod zs u‖ := by
      refine zprod_norm_le zs s0 u r2 (fun ρ hρ => by rw [norm_sub_rev]; exact hzs ρ hρ) (fun ρ hρ => ?_)
      have := norm_sub_norm_le (u - s0) (ρ - s0)
      have e : u - s0 - (ρ - s0) = u - ρ := by ring
      rw [e] at this; have := hzs ρ hρ; linarith
    have hfu := hb u huR
    rw [hfac u huR, hfac s0 hs0R, norm_mul, norm_mul] at hfu
    have hpos : 0 < ‖zprod zs s0‖ := norm_pos_iff.mpr hP0
    have : ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by
      calc ‖zprod zs s0‖ * ‖h u‖ ≤ ‖zprod zs u‖ * ‖h u‖ := by gcongr
        _ ≤ Real.exp M * (‖zprod zs s0‖ * ‖h s0‖) := hfu
        _ = ‖zprod zs s0‖ * (Real.exp M * ‖h s0‖) := by ring
    exact le_of_mul_le_mul_left this hpos
  -- zero-free lemma for φ u = h (s0 + u)
  set φ : ℂ → ℂ := fun u => h (s0 + u) with hφ
  have hball : ∀ u ∈ Metric.ball (0:ℂ) r2, s0 + u ∈ Metric.closedBall s0 r2 ∧ s0 + u ∈ Metric.ball s0 R := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; simp; linarith
    · rw [Metric.mem_ball, dist_eq_norm]; simp; linarith
  have hφd : DifferentiableOn ℂ φ (Metric.ball 0 r2) := by
    intro u hu
    exact ((hhd _ (hball u hu).2).comp u ((differentiableAt_const s0).add differentiableAt_id)).differentiableWithinAt
  have hφne : ∀ u ∈ Metric.ball (0:ℂ) r2, φ u ≠ 0 := fun u hu => hhne _ (hball u hu).1
  have hφb : ∀ u ∈ Metric.ball (0:ℂ) r2, ‖φ u‖ ≤ Real.exp M * ‖φ 0‖ := by
    intro u hu
    have := hmax _ (Metric.closedBall_subset_closedBall (by linarith) (hball u hu).1)
    simpa [hφ] using this
  have hzz : ‖z - s0‖ ≤ r1 := hz
  have key := landau_zero_free_0 hr1 h12 hφd hφne hM hφb hzz
  have hdφ : deriv φ (z - s0) = deriv h z := by
    rw [hφ, deriv_comp_const_add]; congr 1; ring
  have hφz : φ (z - s0) = h z := by simp [hφ]
  rw [hdφ, hφz] at key
  -- log-derivative of f
  have hzR : z ∈ Metric.ball s0 R := by rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hzr2 : z ∈ Metric.closedBall s0 r2 := by rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have hhz : h z ≠ 0 := hhne z hzr2
  have hPz : zprod zs z ≠ 0 := zprod_ne zs z hzne
  have hev : f =ᶠ[nhds z] (fun w => zprod zs w * h w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
    exact hfac w (Metric.ball_subset_closedBall hw)
  have hD := zprod_hasDeriv zs h z (hhd z hzR).hasDerivAt hzne hhz
  rw [hev.deriv_eq, hD.deriv, hfac z (Metric.ball_subset_closedBall hzR)]
  have : zprod zs z * h z * ((zs.map (fun ρ => 1 / (z - ρ))).sum + deriv h z / h z) / (zprod zs z * h z)
      - (zs.map (fun ρ => 1 / (z - ρ))).sum = deriv h z / h z := by
    field_simp; ring
  rw [this]; exact key


lemma zprod_norm_le_pow (zs : List ℂ) (s0 : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, ‖s0 - ρ‖ ≤ c) :
    ‖zprod zs s0‖ ≤ c ^ zs.length := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (norm_nonneg _) hc

lemma zprod_norm_ge_pow (zs : List ℂ) (w : ℂ) (c : ℝ) (hc : 0 ≤ c) (h1 : ∀ ρ ∈ zs, c ≤ ‖w - ρ‖) :
    c ^ zs.length ≤ ‖zprod zs w‖ := by
  induction zs with
  | nil => simp [zprod]
  | cons a zs ih =>
    rw [zprod_cons, norm_mul, List.length_cons, pow_succ, mul_comm (c ^ _)]
    exact mul_le_mul (h1 a (by simp)) (ih (fun ρ hρ => h1 ρ (by simp [hρ]))) (pow_nonneg hc _)
      (norm_nonneg _)

/-- Finite Weierstrass division on a disk for an entire function: all zeros in the inner disk
  are divided out, with the number of steps bounded by the growth (a Jensen-type count). -/
theorem factor_exists {f : ℂ → ℂ} {s0 : ℂ} {r2 R M : ℝ} (hr2 : 0 < r2) (h2R : 2 * r2 < R)
    (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) :
    ∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w := by
  have hR : 0 < R := by linarith
  have step : ∀ n : ℕ, (∃ zs : List ℂ, ∃ h : ℂ → ℂ, zs.length = n ∧ (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧
      Differentiable ℂ h ∧ ∀ w, f w = zprod zs w * h w) ∨
      (∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ ∀ w, f w = zprod zs w * h w) := by
    intro n
    induction n with
    | zero => left; exact ⟨[], f, rfl, by simp, hf, by simp [zprod]⟩
    | succ n ih =>
      rcases ih with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
      · by_cases hne : ∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0
        · right; exact ⟨zs, h, hz, hd, hne, hfac⟩
        · push_neg at hne
          obtain ⟨ρ, hρ, hρ0⟩ := hne
          left
          refine ⟨ρ :: zs, dslope h ρ, by simp [hl], ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [Metric.mem_closedBall, dist_eq_norm] at hρ; exact hρ
            · exact hz x hx
          · have := (Complex.differentiableOn_dslope (s := Set.univ) (c := ρ) (f := h)
              Filter.univ_mem).mpr hd.differentiableOn
            exact differentiableOn_univ.mp this
          · intro w
            rw [hfac w, zprod_cons]
            have := sub_smul_dslope h ρ w
            rw [hρ0, sub_zero, smul_eq_mul] at this
            rw [← this]; ring
      · right; exact hg
  set q : ℝ := (R - r2) / r2 with hq
  have hq1 : 1 < q := by rw [hq, lt_div_iff₀ hr2]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) hq1
  rcases step n with ⟨zs, h, hl, hz, hd, hfac⟩ | hg
  · exfalso
    have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
    have hP0 : zprod zs s0 ≠ 0 := by intro h0; apply hf0; rw [hfac s0, h0, zero_mul]
    have hf0p : 0 < ‖f s0‖ := norm_pos_iff.mpr hf0
    have hA : ‖zprod zs s0‖ ≤ r2 ^ n := by
      rw [← hl]; exact zprod_norm_le_pow zs s0 r2 hr2.le (fun ρ hρ => by rw [norm_sub_rev]; exact hz ρ hρ)
    have hRr : 0 < R - r2 := by linarith
    have hmax : ‖h s0‖ ≤ Real.exp M * ‖f s0‖ / (R - r2) ^ n := by
      have hdc : DiffContOnCl ℂ h (Metric.ball s0 R) := hd.diffContOnCl
      refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc ?_
        (by rw [closure_ball s0 hR.ne']; exact hs0R)
      intro u hu
      rw [frontier_ball s0 hR.ne'] at hu
      have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
      rw [Metric.mem_sphere, dist_eq_norm] at hu
      have hPu : (R - r2) ^ n ≤ ‖zprod zs u‖ := by
        rw [← hl]
        refine zprod_norm_ge_pow zs u (R - r2) hRr.le (fun ρ hρ => ?_)
        have := norm_sub_norm_le (u - s0) (ρ - s0)
        have e : u - s0 - (ρ - s0) = u - ρ := by ring
        rw [e] at this; have := hz ρ hρ; linarith
      have hfu := hb u huR
      rw [hfac u, norm_mul] at hfu
      rw [le_div_iff₀ (pow_pos hRr n)]
      calc ‖h u‖ * (R - r2) ^ n ≤ ‖h u‖ * ‖zprod zs u‖ := by gcongr
        _ = ‖zprod zs u‖ * ‖h u‖ := by ring
        _ ≤ _ := hfu
    have hfs : ‖f s0‖ ≤ r2 ^ n * (Real.exp M * ‖f s0‖ / (R - r2) ^ n) := by
      calc ‖f s0‖ = ‖zprod zs s0‖ * ‖h s0‖ := by rw [hfac s0, norm_mul]
        _ ≤ _ := mul_le_mul hA hmax (norm_nonneg _) (pow_nonneg hr2.le _)
    have hRq : R - r2 = q * r2 := by rw [hq]; field_simp
    rw [hRq, mul_pow] at hfs
    have hr2n : 0 < r2 ^ n := pow_pos hr2 n
    have hqn : 0 < q ^ n := pow_pos (by linarith) n
    have : r2 ^ n * (Real.exp M * ‖f s0‖ / (q ^ n * r2 ^ n)) = Real.exp M * ‖f s0‖ / q ^ n := by
      field_simp
    rw [this, le_div_iff₀ hqn] at hfs
    nlinarith
  · exact hg


lemma zprod_zero_mem (zs : List ℂ) (w : ℂ) (h : zprod zs w = 0) : w ∈ zs := by
  by_contra hc
  exact zprod_ne zs w (fun ρ hρ hwρ => hc (hwρ ▸ hρ)) h

lemma zprod_mem_zero (zs : List ℂ) (w : ℂ) (h : w ∈ zs) : zprod zs w = 0 := by
  by_contra hc
  induction zs with
  | nil => simp at h
  | cons a zs ih =>
    rw [zprod_cons] at hc
    rcases List.mem_cons.mp h with rfl | h'
    · simp at hc
    · exact ih h' (fun h0 => hc (by rw [h0, mul_zero]))

lemma inv_term_re_nonneg {z ρ : ℂ} (h : ρ.re < z.re) : 0 ≤ (1 / (z - ρ)).re := by
  rw [one_div, Complex.inv_re]
  exact div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)

lemma re_sum_ge (zs : List ℂ) (z : ℂ) (hpos : ∀ ρ ∈ zs, ρ.re < z.re) :
    0 ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re ∧
    ∀ ρ0 ∈ zs, (1 / (z - ρ0)).re ≤ ((zs.map (fun ρ => 1 / (z - ρ))).sum).re := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun ρ hρ => hpos ρ (by simp [hρ]))
    have ha := inv_term_re_nonneg (hpos a (by simp))
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    refine ⟨by linarith, fun ρ0 hρ0 => ?_⟩
    rcases List.mem_cons.mp hρ0 with rfl | h'
    · linarith
    · have := ih2 ρ0 h'; linarith

/-- UNCONDITIONAL Landau lemma for entire functions (Titchmarsh 3.9 Lemma α, Re form). -/
theorem landau_entire {f : ℂ → ℂ} {s0 z : ℂ} {r1 r2 R M : ℝ} (hr1 : 0 ≤ r1) (h12 : r1 < r2)
    (h2R : 2 * r2 < R) (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0) (hM : 0 ≤ M)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    (hz : ‖z - s0‖ ≤ r1) (hzeros : ∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) :
    (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 ∧
    ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
      (-deriv f z / f z).re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 - (1 / (z - ρ)).re := by
  have hr2 : 0 < r2 := by linarith
  obtain ⟨zs, h, hzs, hd, hne, hfac⟩ := factor_exists hr2 h2R hf hf0 hb
  have hzsz : ∀ ρ ∈ zs, ρ.re < z.re := by
    intro ρ hρ
    refine hzeros ρ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzs ρ hρ) ?_
    rw [hfac ρ, zprod_mem_zero zs ρ hρ, zero_mul]
  have hzne : ∀ ρ ∈ zs, z ≠ ρ := fun ρ hρ hzρ => by have := hzsz ρ hρ; rw [hzρ] at this; linarith
  have key := landau_factored hr1 h12 h2R.le zs hzs hd.differentiableOn hne (fun w _ => hfac w) hf0 hM hb hz hzne
  set S := (zs.map (fun ρ => 1 / (z - ρ))).sum with hS
  set E := deriv f z / f z - S with hE
  have hre : (-deriv f z / f z).re = -S.re - E.re := by
    have : -deriv f z / f z = -S - E := by rw [hE, neg_div]; ring
    rw [this]; simp
  have hEre : -E.re ≤ 8 * (M + 1) * r2 / (r2 - r1) ^ 2 := by
    have := Complex.abs_re_le_norm E
    have := neg_abs_le E.re
    linarith
  obtain ⟨hS0, hS1⟩ := re_sum_ge zs z hzsz
  refine ⟨by rw [hre]; linarith, fun ρ hρ hρ0 => ?_⟩
  have hmem : ρ ∈ zs := by
    apply zprod_zero_mem
    rw [hfac ρ] at hρ0
    rcases mul_eq_zero.mp hρ0 with h1 | h1
    · exact h1
    · exact absurd h1 (hne ρ hρ)
  have := hS1 ρ hmem
  rw [hre]; linarith

#print axioms landau_entire
