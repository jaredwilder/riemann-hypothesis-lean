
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
