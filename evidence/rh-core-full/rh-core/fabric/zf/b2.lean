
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

#print axioms landau_factored
