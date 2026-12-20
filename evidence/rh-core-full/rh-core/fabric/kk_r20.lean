import Mathlib
open Complex

noncomputable def emD (a : ℝ) (s : ℂ) : ℂ :=
  (((a:ℝ):ℂ) ^ (1 - s) - (((a + 1 : ℝ)) : ℂ) ^ (1 - s)) / (s - 1) - (((a + 1 : ℝ)) : ℂ) ^ (-s)

theorem emD_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s) - (u : ℂ) ^ (1 - s) / (1 - s)
  have hF : ∀ x ∈ Set.uIcc a (a+1), HasDerivAt F (-s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have := (d0.mul d1).sub (d2.div_const (1 - s))
    convert this using 1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) * x := by
      rw [show -s = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]; ring_nf
    rw [e1, e2]
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => -s * ((((x - a : ℝ)) : ℂ) * (x : ℂ) ^ (-s - 1))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul (by fun_prop)
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  have key : s * ∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1) = F a - F (a+1) := by
    linear_combination (-1 : ℂ) * hI
  rw [key]
  simp only [F, emD]
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf

theorem emI_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (u : ℝ) (hu : u ∈ Set.Icc a (a+1)) :
    ‖(((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-(s.re + 1)) := by
  have hup : 0 < u := lt_of_lt_of_le ha hu.1
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [hu.1])]
  have : (-s - 1).re = -(s.re + 1) := by simp; ring
  rw [this]
  have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
  nlinarith [hu.2]

theorem emD_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => emI_pt a ha s u ⟨hu.1.le, hu.2⟩)) ?_
  · refine hle.trans (le_of_eq ?_)
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt

theorem emD_bound_pt (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * a ^ (-(s.re + 1)) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 1)
    (C := a ^ (-(s.re + 1)))
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1)) (by
      intro u hu
      rw [Set.uIoc_of_le (by linarith)] at hu
      refine (emI_pt a ha s u ⟨hu.1.le, hu.2⟩).trans ?_
      exact Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith))
  refine this.trans (le_of_eq ?_)
  rw [show a + 1 - a = 1 by ring]; simp

open Filter Topology

theorem tele_tsum {E : Type*} [NormedAddCommGroup E] (f : ℕ → E) (l : E)
    (hs : Summable (fun n => f n - f (n+1))) (h : Tendsto f atTop (𝓝 l)) :
    ∑' n, (f n - f (n+1)) = f 0 - l := by
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n => ∑ i ∈ Finset.range n, (f i - f (i+1))) atTop (𝓝 (f 0 - l)) := by
    simp_rw [Finset.sum_range_sub']; exact tendsto_const_nhds.sub h
  exact tendsto_nhds_unique h1 h2

theorem rpow_tend_zero (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ((N:ℝ) + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) = (N:ℝ) ^ (-σ) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hnn : ∀ k : ℕ, 0 ≤ ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : ((N:ℝ) + (k+1:ℕ)) ^ (-σ) ≤ ((N:ℝ) + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := (N:ℝ) ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => ((N:ℝ) + k) ^ (-σ)) 0 hsum (rpow_tend_zero N hN σ hσ)
  simpa using this

noncomputable def emTail (N : ℕ) (s : ℂ) : ℂ := ∑' k : ℕ, emD ((N:ℝ) + k) s

theorem emD_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / s.re * (((N:ℝ) + k) ^ (-s.re) - ((N:ℝ) + (k+1:ℕ)) ^ (-s.re)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emD_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  field_simp

theorem emTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound N hN s hs0 hs)

/-- R2: the tail bound. -/
theorem emTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound N hN s hs0 hs) (emTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def emMain (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) - emTail N s

theorem em_of_one_lt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s = emMain N s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hfs : Summable f := by
    have := (Complex.summable_one_div_nat_cpow.2 hs)
    exact (summable_nat_add_iff 1).2 this |>.congr (fun n => by simp [hf])
  have hz : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsplit := hfs.sum_add_tsum_nat_add N
  set B : ℕ → ℂ := fun k => ((((N:ℝ) + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + N) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff N).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD ((N:ℝ) + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := emTail_summable N hN s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = ((N:ℝ) + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero N hN (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : emTail N s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold emTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + N) := tsum_congr hBf
  unfold emMain
  rw [hT, hA, hBsum, hz]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  linear_combination (-1 : ℂ) * hsplit
theorem halfplane_ne_one_preconnected : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 0 < z.re ∧ 0 < z.im} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected)
  have hB : IsPreconnected {z : ℂ | 0 < z.re ∧ z.im < 0} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected)
  have hC : IsPreconnected {z : ℂ | 0 < z.re ∧ z.re < 1} :=
    (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected)
  have hD : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA := hC.union (1/2 + Complex.I) (by norm_num) (by norm_num) hA
  have hCAB := hCA.union (1/2 - Complex.I) (Or.inl (by norm_num)) (by norm_num) hB
  have hall := hCAB.union (2 + Complex.I) (by simp only [Set.mem_union, Set.mem_setOf_eq]; norm_num) (by norm_num) hD
  convert hall using 1
  ext z
  simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff, Set.mem_union]
  constructor
  · rintro ⟨h0, h1⟩
    rcases lt_trichotomy z.re 1 with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h0, h⟩))
    · rcases lt_trichotomy z.im 0 with i | i | i
      · exact Or.inl (Or.inr ⟨h0, i⟩)
      · exact absurd (Complex.ext (by simpa using h) (by simpa using i)) h1
      · exact Or.inl (Or.inl (Or.inr ⟨h0, i⟩))
    · exact Or.inr h
  · rintro (((⟨h0, h⟩ | ⟨h0, h⟩) | ⟨h0, h⟩) | h)
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h0, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩

theorem emTail_diff (N : ℕ) (hN : 1 ≤ N) : DifferentiableOn ℂ (emTail N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  intro z hz
  have hz0 : 0 < z.re := hz.1
  have hz1 : z ≠ 1 := hz.2
  set δ := z.re / 2
  set R := ‖z‖ + 1
  set U : Set ℂ := {s | δ < s.re ∧ ‖s‖ < R} \ {1}
  have hU : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).sdiff isClosed_singleton
  have hzU : z ∈ U := ⟨⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩, hz1⟩
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hsum : Summable (fun k : ℕ => R * ((k : ℝ) + 1) ^ (-(δ + 1))) := by
    apply Summable.mul_left
    have h := (Real.summable_nat_rpow (p := -(δ + 1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  have hd : DifferentiableOn ℂ (emTail N) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      have hs1 : s ≠ 1 := hs.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      have hpos1 : (0:ℝ) < (N:ℝ) + k + 1 := by positivity
      unfold emD
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.sub
      · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
        · apply DifferentiableAt.sub
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos.ne'))
          · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
              (Or.inl (by exact_mod_cast hpos1.ne'))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < (N:ℝ) + k := by positivity
      refine (emD_bound_pt ((N:ℝ) + k) hpos s (by linarith) hs.2).trans ?_
      have e1 : ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ ((N:ℝ) + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) (by linarith)
      have e2 : ((N:ℝ) + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ ((N:ℝ) + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * ((N:ℝ) + k) ^ (-(s.re + 1)) ≤ R * ((N:ℝ) + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

/-- R1: first-order Euler–Maclaurin on Re s > 0, s ≠ 1. -/
theorem zeta_euler_maclaurin (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
      - ∑' k : ℕ, emD ((N:ℝ) + k) s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hg : AnalyticOnNhd ℂ (emMain N) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have dS : DifferentiableAt ℂ (fun s : ℂ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) z := by
      apply DifferentiableAt.fun_sum
      intro n _
      apply DifferentiableAt.div (differentiableAt_const _)
      · exact differentiableAt_id.const_cpow (Or.inl (by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'))
      · intro h
        rw [Complex.cpow_eq_zero_iff] at h
        have hn : ((n:ℂ) + 1) ≠ 0 := by
          have : (0:ℝ) < (n:ℝ) + 1 := by positivity
          exact_mod_cast this.ne'
        exact hn h.1
    have dP : DifferentiableAt ℂ (fun s : ℂ => (N : ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hN0)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (emTail N) z :=
      (emTail_diff N hN z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dS.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ riemannZeta ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) riemannZeta (emMain N) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact em_of_one_lt N hN z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

/-- R4: the certified-check criterion. -/
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith

theorem emD_bound_strict (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ < ‖s‖ * ((a ^ (-s.re) - (a + 1) ^ (-s.re)) / s.re) := by
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at hs0)
  rw [emD_integral a ha s hs, norm_mul]
  apply mul_lt_mul_of_pos_left _ hsn
  have hc1 : ContinuousOn (fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact ((continuousAt_id.sub continuousAt_const).mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hc2 : ContinuousOn (fun u : ℝ => u ^ (-(s.re + 1))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * u ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]))
    (hc1.intervalIntegrable_of_Icc (by linarith))
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show a < a + 1 by linarith) hc1 hc2
    (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      have hp : 0 ≤ u ^ (-(s.re + 1)) := by positivity
      nlinarith [hu.2])
    ⟨a, ⟨le_rfl, by linarith⟩, by simp; positivity⟩
  refine lt_of_le_of_lt hle (lt_of_lt_of_le hlt (le_of_eq ?_))
  rw [integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 1) + 1 = -s.re := by ring
  rw [this]
  field_simp
  ring

theorem emTail_bound_strict (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ < ‖s‖ * (N:ℝ) ^ (-s.re) / s.re := by
  have ht := tele_real N hN s.re hs0
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  unfold emTail
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm (emTail_summable N hN s hs0 hs).norm) ?_
  have h0 : ‖emD ((N:ℝ) + (0:ℕ)) s‖ <
      ‖s‖ / s.re * (((N:ℝ) + (0:ℕ)) ^ (-s.re) - ((N:ℝ) + (0+1:ℕ)) ^ (-s.re)) := by
    have := emD_bound_strict ((N:ℝ) + (0:ℕ)) (by simp; linarith) s hs0 hs
    refine this.trans_le (le_of_eq ?_)
    push_cast; ring_nf
  refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (emD_shift_bound N hN s hs0 hs) h0
    (emTail_summable N hN s hs0 hs).norm (ht.1.mul_left _)) (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

/-- R3 (general form): ζ(s) ≠ 0 when 0 < Re s, s ≠ 1 and ‖s - 1‖ ≤ Re s. -/
theorem zeta_ne_zero_of_norm_sub_one_le (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ ≤ s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_bound_strict 1 le_rfl s h0 h1
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1]
    field_simp
    ring
  rw [hT, norm_div] at hb
  simp at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_lt_div_iff₀ hn1 h0] at hb
  nlinarith

/-- R3 (THE CARVE): a parabola-shaped zero-free region inside Q. -/
theorem zeta_ne_zero_parabola (s : ℂ) (h1 : 1 / 2 < s.re) (h2 : s.re < 1)
    (h3 : s.im ^ 2 ≤ 2 * s.re - 1) : riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_norm_sub_one_le s (by linarith) hs1
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hn := norm_nonneg (s - 1)
  nlinarith


theorem emD_bound_half (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emD a s‖ ≤ ‖s‖ * (a ^ (-(s.re + 1)) / 2) := by
  rw [emD_integral a ha s hs, norm_mul]
  gcongr
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 1))
    (g := fun u : ℝ => (u - a) * a ^ (-(s.re + 1))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hu.1])]
      have : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [this]
      have h1 : u ^ (-(s.re + 1)) ≤ a ^ (-(s.re + 1)) :=
        Real.rpow_le_rpow_of_nonpos ha hu.1.le (by linarith)
      have h2 : 0 ≤ u - a := by linarith [hu.1]
      exact mul_le_mul_of_nonneg_left h1 h2))
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable _ _)
  refine hle.trans (le_of_eq ?_)
  have hI : ∫ x in a..(a+1), (x - a) = 1/2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x)]
    simp [integral_id]
  rw [intervalIntegral.integral_mul_const, hI]
  ring

theorem p32_tele (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(3/2:ℝ)) ≤ 2 * (n ^ (-(1/2:ℝ)) - (n + 1) ^ (-(1/2:ℝ))) := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(3/2:ℝ))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(3/2:ℝ)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by norm_num))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by norm_num, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(3/2:ℝ) + 1 = -(1/2) := by norm_num
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  linarith

theorem sum32 : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(3/2:ℝ)) ≤ 1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ)) := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    have h := (Real.summable_nat_rpow (p := -(3/2:ℝ))).2 (by norm_num)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 2 (by norm_num) (1/2) (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ)) ≤
      2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := p32_tele ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    linarith
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(3/2:ℝ))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 ((ht.1.mul_left 2).congr (fun k => by ring))
  have hR : ∑' k : ℕ, (2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
      = 2 * 2 ^ (-(1/2:ℝ)) := by
    have : (fun k : ℕ => 2 * (((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - 2 * (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ)))
        = fun k : ℕ => 2 * ((((2:ℕ):ℝ) + k) ^ (-(1/2:ℝ)) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-(1/2:ℝ))) := by
      funext k; ring
    rw [this, tsum_mul_left, ht.2]; push_cast; ring
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(3/2:ℝ)) = 2 ^ (-(3/2:ℝ)) := by norm_num
  rw [f0, f1]
  linarith

theorem emTail_one_bound (s : ℂ) (h : 1/2 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(3/2:ℝ)) + 2 * 2 ^ (-(1/2:ℝ))) / 2) := by
  have h0 : 0 < s.re := by linarith
  have hS := sum32
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(3/2:ℝ))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    have : ((k:ℝ) + 1) ^ (-(s.re + 1)) ≤ ((k:ℝ) + 1) ^ (-(3/2:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hn := norm_nonneg s
    nlinarith
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

theorem two_rpow_facts : 0 < (2:ℝ) ^ (-(1/2:ℝ)) ∧ ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 ∧
    (2:ℝ) ^ (-(3/2:ℝ)) = (2:ℝ) ^ (-(1/2:ℝ)) / 2 := by
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · rw [show (-(3/2:ℝ)) = -(1/2) + -1 by norm_num, Real.rpow_add (by norm_num)]
    norm_num
    ring

/-- First certified zero-free rectangle of the core: 1/2 < σ < 1, |t| ≤ 1/2. -/
theorem core_zero_free_low (s : ℂ) (h1 : 1/2 < s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1/2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have e := zeta_euler_maclaurin 1 le_rfl s h0 hs1
  rw [hz] at e
  have hb := emTail_one_bound s h1 hs1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  obtain ⟨hr0, hr2, hr3⟩ := two_rpow_facts
  rw [hr3] at hb
  set r := (2:ℝ) ^ (-(1/2:ℝ))
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + r / 2 + 2 * r) / 2))) hsn
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have him : s.im ^ 2 ≤ 1/4 := by
    have := abs_le.1 h4; nlinarith
  have hle : ‖s - 1‖ ≤ r := by
    have : ‖s - 1‖ ^ 2 ≤ r ^ 2 := by rw [hsq, hr2]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0.le (by norm_num)).1 this
  have hr34 : r < 3/4 := by nlinarith
  nlinarith


theorem pgen_tele (σ : ℝ) (hσ : 0 < σ) (n : ℝ) (hn : 1 ≤ n) :
    (n + 1) ^ (-(σ+1)) ≤ (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
  have hc : ContinuousOn (fun u : ℝ => u ^ (-(σ+1))) (Set.uIcc n (n+1)) := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := by linarith [hu.1]
    exact (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne')).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show n ≤ n + 1 by linarith)
    (intervalIntegrable_const (c := (n + 1) ^ (-(σ+1)))) hc.intervalIntegrable
    (fun u hu => Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith))
  rw [intervalIntegral.integral_const, integral_rpow (Or.inr ⟨by intro h; linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)] at hmono
  have e : -(σ+1) + 1 = -σ := by ring
  rw [e] at hmono
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
  have e2 : ((n + 1) ^ (-σ) - n ^ (-σ)) / (-σ) = (n ^ (-σ) - (n + 1) ^ (-σ)) / σ := by
    rw [div_neg, ← neg_div, neg_sub]
  linarith

theorem sumgen (σ : ℝ) (hσ : 0 < σ) : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 1 / σ := by
  have hs : Summable (fun k : ℕ => ((k:ℝ) + 1) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff 1).2 h
    simpa using this
  refine ⟨hs, ?_⟩
  have ht := tele_real 1 le_rfl σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((1:ℕ):ℝ) + k) ^ (-σ) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((1:ℝ) + k) (by linarith)
    have e1 : (((k + 1 : ℕ) : ℝ)) + 1 = (1:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((1:ℕ):ℝ) + (k+1:ℕ)) = (1:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((1:ℕ):ℝ) + k) = (1:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3]
    rw [one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 1 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  rw [f0]
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hle
  linarith

theorem emTail_one_bound_gen (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 1 / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  have := hS.2
  nlinarith

/-- Zero-free disc criterion: ζ(s) ≠ 0 when 0 < σ and ‖s - 1‖ (σ+1) < 2σ. -/
theorem zeta_ne_zero_of_disc (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (s.re + 1) < 2 * s.re) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  have hK : 1 ≤ ‖s - 1‖ * ((1 + 1 / s.re) / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * ((1 + 1 / s.re) / 2))) hsn
  have e2 : ‖s - 1‖ * ((1 + 1 / s.re) / 2) = ‖s - 1‖ * (s.re + 1) / (2 * s.re) := by
    field_simp
  rw [e2, le_div_iff₀ (by linarith)] at hK
  linarith

theorem disc_of_sq (s : ℂ) (h0 : 0 < s.re)
    (h : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2) :
    ‖s - 1‖ * (s.re + 1) < 2 * s.re := by
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hp : 0 ≤ ‖s - 1‖ * (s.re + 1) := mul_nonneg (norm_nonneg _) (by linarith)
  have : (‖s - 1‖ * (s.re + 1)) ^ 2 < (2 * s.re) ^ 2 := by rw [mul_pow, hsq]; exact h
  exact (pow_lt_pow_iff_left₀ hp (by linarith) (by norm_num)).1 this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 4/5 is zero-free. -/
theorem core_zero_free_34 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 4/5) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc s (by linarith) hs1
  apply disc_of_sq s (by linarith)
  have ht : s.im ^ 2 ≤ 16/25 := by have := abs_le.1 h4; nlinarith
  have hA : 0 ≤ (s.re + 1) ^ 2 := sq_nonneg _
  have hB : ((s.re - 1) ^ 2 + s.im ^ 2) * (s.re + 1) ^ 2 ≤ ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have hC : ((s.re - 1) ^ 2 + 16/25) * (s.re + 1) ^ 2 < (2 * s.re) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le), mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le)) (sub_nonneg.2 h1)]
  linarith


theorem sumgen2 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 2 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 2 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 2
  have hb : ∀ k : ℕ, ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((2:ℕ):ℝ) + k) ^ (-σ) - (((2:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((2:ℝ) + k) (by linarith)
    have e1 : (((k + 2 : ℕ) : ℝ)) + 1 = (2:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((2:ℕ):ℝ) + (k+1:ℕ)) = (2:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((2:ℕ):ℝ) + k) = (2:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 2 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 2).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  rw [f0, f1]
  have : 1 / σ * ((2:ℕ):ℝ) ^ (-σ) = 2 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen2 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS2 := sumgen2 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

/-- Sharper disc criterion: ‖s - 1‖ (1 + 2^-(σ+1) + 2^-σ/σ) < 2 ⇒ ζ(s) ≠ 0. -/
theorem zeta_ne_zero_of_disc2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) < 2) : riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen2 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_34 : (2:ℝ) ^ (-(3/4:ℝ)) ≤ 3/5 := by
  have hp : 0 < (2:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h4 : ((2:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h4] at this; norm_num at this

theorem K_le_34 (σ : ℝ) (hσ : 3/4 ≤ σ) : 1 + (2:ℝ) ^ (-(σ+1)) + 2 ^ (-σ) / σ ≤ 21/10 := by
  have hx : (2:ℝ) ^ (-σ) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-σ) := by positivity
  have e : (2:ℝ) ^ (-(σ+1)) = 2 ^ (-σ) / 2 := by
    rw [show -(σ+1) = -σ + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  rw [e]
  have : 2 ^ (-σ) / σ ≤ 4/5 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 9/10 is zero-free. -/
theorem core_zero_free_34_910 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 9/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hK := K_le_34 s.re h1
  have hK0 : 0 < 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re := by
    have : 0 < (2:ℝ) ^ (-(s.re+1)) := by positivity
    have : 0 < (2:ℝ) ^ (-s.re) / s.re := by apply div_pos (by positivity) (by linarith)
    linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 81/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 20/21 := by
    have : ‖s - 1‖ ^ 2 < (20/21) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (21/10) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 20/21 * (21/10) := by nlinarith
    _ = 2 := by norm_num

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 1 is zero-free. -/
theorem core_zero_free_910_1 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 1) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 2/3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 59/30 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 1 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 101/100 := by
    have : ‖s - 1‖ ^ 2 < (101/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (59/30) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 101/100 * (59/30) := by nlinarith
    _ < 2 := by norm_num


theorem two_rpow_35 : (2:ℝ) ^ (-(3/5:ℝ)) ≤ 33/50 := by
  have hp : 0 < (2:ℝ) ^ (-(3/5:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(3/5:ℝ))) ^ 5 = 1/8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (5:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/5 ≤ σ < 1, |t| ≤ 7/10 is zero-free. -/
theorem core_zero_free_35_710 (s : ℂ) (h1 : 3/5 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 7/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc2 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 33/50 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_35
  have hx0 : 0 < (2:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 2 ^ (-s.re) / s.re ≤ 11/10 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re ≤ 243/100 := by rw [e]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 49/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 81/100 := by
    have : ‖s - 1‖ ^ 2 < (81/100) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 2 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (243/100) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 81/100 * (243/100) := by nlinarith
    _ < 2 := by norm_num


theorem sumgen3 (σ : ℝ) (hσ : 0 < σ) :
    ∑' k : ℕ, ((k:ℝ) + 1) ^ (-(σ+1)) ≤ 1 + 2 ^ (-(σ+1)) + 3 ^ (-(σ+1)) + 3 ^ (-σ) / σ := by
  have hs := (sumgen σ hσ).1
  have ht := tele_real 3 (by norm_num) σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 3
  have hb : ∀ k : ℕ, ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1)) ≤
      1 / σ * ((((3:ℕ):ℝ) + k) ^ (-σ) - (((3:ℕ):ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((3:ℝ) + k) (by linarith)
    have e1 : (((k + 3 : ℕ) : ℝ)) + 1 = (3:ℝ) + k + 1 := by push_cast; ring
    have e2 : (((3:ℕ):ℝ) + (k+1:ℕ)) = (3:ℝ) + k + 1 := by push_cast; ring
    have e3 : (((3:ℕ):ℝ) + k) = (3:ℝ) + k := by push_cast; ring
    rw [e1, e2, e3, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((((k + 3 : ℕ) : ℝ)) + 1) ^ (-(σ+1))) :=
    (summable_nat_add_iff 3).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have f0 : (((0:ℕ):ℝ) + 1) ^ (-(σ+1)) = 1 := by simp
  have f1 : (((1:ℕ):ℝ) + 1) ^ (-(σ+1)) = 2 ^ (-(σ+1)) := by norm_num
  have f2 : (((2:ℕ):ℝ) + 1) ^ (-(σ+1)) = 3 ^ (-(σ+1)) := by norm_num
  rw [f0, f1, f2]
  have : 1 / σ * ((3:ℕ):ℝ) ^ (-σ) = 3 ^ (-σ) / σ := by push_cast; ring
  linarith

theorem emTail_one_bound_gen3 (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail 1 s‖ ≤ ‖s‖ * ((1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) / 2) := by
  have hS := sumgen s.re h0
  have hS3 := sumgen3 s.re h0
  have hb : ∀ k : ℕ, ‖emD (((1:ℕ):ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((k:ℝ) + 1) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half (((1:ℕ):ℝ) + k) (by push_cast; linarith) s h0 hs).trans ?_
    have e : (((1:ℕ):ℝ) + k) = (k:ℝ) + 1 := by push_cast; ring
    rw [e]
    apply le_of_eq; ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable 1 le_rfl s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable 1 le_rfl s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn := norm_nonneg s
  nlinarith

theorem zeta_ne_zero_of_disc3 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) < 2) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hz] at e
  have hb := emTail_one_bound_gen3 s h0 h1
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hT : emTail 1 s = s / (s - 1) := by
    unfold emTail
    simp only [Nat.cast_one] at e ⊢
    simp at e
    have eT : ∑' (k : ℕ), emD (1 + (k:ℝ)) s = 1 + (s - 1)⁻¹ := by linear_combination e
    rw [eT, eq_div_iff hs1']
    field_simp
    ring
  rw [hT, norm_div] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 (by rintro rfl; simp at h0)
  rw [div_le_iff₀ hn1] at hb
  set K := 1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re
  have hK : 1 ≤ ‖s - 1‖ * (K / 2) := by
    exact le_of_mul_le_mul_left (by nlinarith : ‖s‖ * 1 ≤ ‖s‖ * (‖s - 1‖ * (K / 2))) hsn
  linarith

theorem two_rpow_910 : (2:ℝ) ^ (-(9/10:ℝ)) ≤ 536/1000 := by
  have hp : 0 < (2:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((2:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/512 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

theorem three_rpow_910 : (3:ℝ) ^ (-(9/10:ℝ)) ≤ 373/1000 := by
  have hp : 0 < (3:ℝ) ^ (-(9/10:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(9/10:ℝ))) ^ 10 = 1/19683 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (10:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 9/10 ≤ σ < 1, |t| ≤ 11/10 is zero-free. -/
theorem core_zero_free_910_1110 (s : ℂ) (h1 : 9/10 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 11/10) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 536/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_910
  have hy : (3:ℝ) ^ (-s.re) ≤ 373/1000 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_910
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 415/1000 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 1808/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 121/100 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 1105/1000 := by
    have : ‖s - 1‖ ^ 2 < (1105/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (1808/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 1105/1000 * (1808/1000) := by nlinarith
    _ < 2 := by norm_num


theorem three_rpow_34 : (3:ℝ) ^ (-(3/4:ℝ)) ≤ 44/100 := by
  have hp : 0 < (3:ℝ) ^ (-(3/4:ℝ)) := by positivity
  have h5 : ((3:ℝ) ^ (-(3/4:ℝ))) ^ 4 = 1/27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  by_contra h
  push_neg at h
  have := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4:ℕ) ≠ 0)
  rw [h5] at this; norm_num at this

/-- Carve: 3/4 ≤ σ < 1, |t| ≤ 19/20 is zero-free. -/
theorem core_zero_free_34_1920 (s : ℂ) (h1 : 3/4 ≤ s.re) (h2 : s.re < 1) (h4 : |s.im| ≤ 19/20) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  apply zeta_ne_zero_of_disc3 s (by linarith) hs1
  have hx : (2:ℝ) ^ (-s.re) ≤ 3/5 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans two_rpow_34
  have hy : (3:ℝ) ^ (-s.re) ≤ 44/100 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans three_rpow_34
  have hy0 : 0 < (3:ℝ) ^ (-s.re) := by positivity
  have e : (2:ℝ) ^ (-(s.re+1)) = 2 ^ (-s.re) / 2 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have e3 : (3:ℝ) ^ (-(s.re+1)) = 3 ^ (-s.re) / 3 := by
    rw [show -(s.re+1) = -s.re + -1 by ring, Real.rpow_add (by norm_num)]; norm_num; ring
  have hd : 3 ^ (-s.re) / s.re ≤ 44/75 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hK : 1 + (2:ℝ) ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re ≤ 2034/1000 := by
    rw [e, e3]; linarith
  have hsq : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ht : s.im ^ 2 ≤ 361/400 := by have := abs_le.1 h4; nlinarith
  have hn : ‖s - 1‖ < 983/1000 := by
    have : ‖s - 1‖ ^ 2 < (983/1000) ^ 2 := by rw [hsq]; nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 this
  calc ‖s - 1‖ * (1 + 2 ^ (-(s.re+1)) + 3 ^ (-(s.re+1)) + 3 ^ (-s.re) / s.re) ≤ ‖s - 1‖ * (2034/1000) :=
        mul_le_mul_of_nonneg_left hK (norm_nonneg _)
    _ < 983/1000 * (2034/1000) := by nlinarith
    _ < 2 := by norm_num


theorem shiftsum (N : ℕ) (hN : 1 ≤ N) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+1))) ∧
    ∑' k : ℕ, ((N:ℝ) + k) ^ (-(σ+1)) ≤ (N:ℝ) ^ (-(σ+1)) + (N:ℝ) ^ (-σ) / σ := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : Summable (fun k : ℕ => ((N:ℝ) + k) ^ (-(σ+1))) := by
    have h := (Real.summable_nat_rpow (p := -(σ+1))).2 (by linarith)
    have := (summable_nat_add_iff N).2 h
    refine this.congr (fun k => ?_)
    push_cast; ring_nf
  refine ⟨hs, ?_⟩
  have ht := tele_real N hN σ hσ
  have hsplit := hs.sum_add_tsum_nat_add 1
  have hb : ∀ k : ℕ, ((N:ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (-(σ+1)) ≤
      1 / σ * (((N:ℝ) + k) ^ (-σ) - ((N:ℝ) + (k+1:ℕ)) ^ (-σ)) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    have := pgen_tele σ hσ ((N:ℝ) + k) (by linarith)
    have e1 : (N:ℝ) + ((k + 1 : ℕ) : ℝ) = (N:ℝ) + k + 1 := by push_cast; ring
    rw [e1, one_div_mul_eq_div]
    exact this
  have hs2 : Summable (fun k : ℕ => ((N:ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (-(σ+1))) :=
    (summable_nat_add_iff 1).2 hs
  have hle := Summable.tsum_le_tsum hb hs2 (ht.1.mul_left (1 / σ))
  rw [tsum_mul_left, ht.2] at hle
  beta_reduce at hsplit
  rw [← hsplit, Finset.sum_range_one]
  simp only [Nat.cast_zero, add_zero]
  have : 1 / σ * (N:ℝ) ^ (-σ) = (N:ℝ) ^ (-σ) / σ := by ring
  linarith

theorem emTail_half_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emTail N s‖ ≤ ‖s‖ / 2 * ((N:ℝ) ^ (-(s.re+1)) + (N:ℝ) ^ (-s.re) / s.re) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hS := shiftsum N hN s.re h0
  have hb : ∀ k : ℕ, ‖emD ((N:ℝ) + k) s‖ ≤ ‖s‖ / 2 * (((N:ℝ) + k) ^ (-(s.re+1))) := by
    intro k
    have hk := (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    refine (emD_bound_half ((N:ℝ) + k) (by linarith) s h0 hs).trans (le_of_eq ?_)
    ring
  unfold emTail
  refine (norm_tsum_le_tsum_norm (emTail_summable N hN s h0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum hb (emTail_summable N hN s h0 hs).norm
    (hS.1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have hn : 0 ≤ ‖s‖ / 2 := by positivity
  exact mul_le_mul_of_nonneg_left hS.2 hn

/-- Sharper certificate criterion (half-bound tail), any N ≥ 1. -/
theorem zeta_ne_zero_of_main_half (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ / 2 * ((N:ℝ) ^ (-(s.re+1)) + (N:ℝ) ^ (-s.re) / s.re) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hz] at e
  have hb := emTail_half_bound N hN s h0 h1
  have : ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1) = emTail N s := by
    unfold emTail; linear_combination -e
  rw [this] at h
  linarith


noncomputable def P2 (v : ℝ) : ℝ := (v ^ 2 - v + 1/6) / 2

theorem P2_abs (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) : |P2 v| ≤ 1/12 := by
  unfold P2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (v - 1/2)]

noncomputable def mainD (a : ℝ) (s : ℂ) : ℂ :=
  (1/2) * ((a:ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s))
    + s / 12 * ((((a + 1 : ℝ)) : ℂ) ^ (-s - 1) - (a:ℂ) ^ (-s - 1))

theorem emD_second (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emD a s = mainD a s + s * (s + 1) *
      ∫ u in a..(a+1), ((P2 (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set F : ℝ → ℂ := fun u => -s * ((P2 (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
    - (((u - a - 1/2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s) + (u : ℂ) ^ (1 - s) / (1 - s) with hFdef
  have hF : ∀ x ∈ Set.uIcc a (a+1),
      HasDerivAt F (s * (s + 1) * (((P2 (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hxp.ne'
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have dPr : HasDerivAt (fun u : ℝ => P2 (u - a)) (x - a - 1/2) x := by
      have h := ((((hasDerivAt_id x).sub_const a).pow 2).sub ((hasDerivAt_id x).sub_const a)).add_const (1/6)
      have h2 := h.div_const 2
      unfold P2
      convert h2 using 1
      simp; ring
    have dP := dPr.ofReal_comp
    have dL : HasDerivAt (fun u : ℝ => (((u - a - 1/2 : ℝ)) : ℂ)) 1 x := by
      have := (((hasDerivAt_id x).sub_const a).sub_const (1/2)).ofReal_comp
      simpa using this
    have := (((dP.mul d1).const_mul (-s)).sub (dL.mul d2)).add (d3.div_const (1 - s))
    have hfun : F = fun u : ℝ => -s * (((P2 (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
        - (((u - a - 1/2 : ℝ)) : ℂ) * (u : ℂ) ^ (-s) + (u : ℂ) ^ (1 - s) / (1 - s) := by
      rw [hFdef]; funext u; ring
    rw [hfun]
    convert this using 1
    have e1 : (-s - 1 - 1) = -s - 2 := by ring
    have e2 : (1 - s - 1) = -s := by ring
    have eB : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) * x := by
      rw [show -s - 1 = (-s - 2) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have eA : ∀ c : ℂ, (x : ℂ) ^ (c + 1) = (x : ℂ) ^ c * x := fun c => by
      rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    have eC : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 2) * x * x := by
      have h := eA (-s - 1)
      rw [show (-s - 1) + 1 = -s by ring] at h
      rw [h, eB]
    rw [e1, e2, eB, eC]
    unfold P2
    field_simp
    push_cast
    ring
  have hcont : ContinuousOn (fun x : ℝ => s * (s + 1) * (((P2 (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)))
      (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul
    · unfold P2; fun_prop
    · exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  have pa : P2 (a - a) = 1/12 := by unfold P2; ring
  have pb : P2 (a + 1 - a) = 1/12 := by unfold P2; ring
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [hFdef, pa, pb]
  unfold emD mainD
  have : (s - 1) = -(1 - s) := by ring
  rw [this]
  field_simp
  push_cast
  ring_nf


theorem emR_bound (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) :
    ‖∫ u in a..(a+1), ((P2 (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤
      (a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (12 * (s.re + 1)) := by
  have hc : ContinuousOn (fun u : ℝ => 1/12 * u ^ (-(s.re + 2))) (Set.Icc a (a+1)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((P2 (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => 1/12 * u ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => by
      have hup : 0 < u := lt_of_lt_of_le ha hu.1.le
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real, Real.norm_eq_abs]
      have : (-s - 2).re = -(s.re + 2) := by simp; ring
      rw [this]
      have hp := P2_abs (u - a) (by linarith [hu.1]) (by linarith [hu.2])
      exact mul_le_mul_of_nonneg_right hp (by positivity)))
    (hc.intervalIntegrable_of_Icc (by linarith))
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
  have : -(s.re + 2) + 1 = -(s.re + 1) := by ring
  rw [this]
  have : s.re + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem zeta_second_order_one (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - (1/2 + 1/(s - 1) + s/12)‖ ≤ ‖s * (s + 1)‖ / (12 * (s.re + 1)) := by
  set ak : ℕ → ℝ := fun k => ((1:ℕ):ℝ) + (k:ℝ) with hak
  have hakp : ∀ k, 0 < ak k := fun k => by simp [hak]; positivity
  have hak1 : ∀ k : ℕ, ((1:ℕ):ℝ) + ((k+1 : ℕ):ℝ) = ak k + 1 := fun k => by simp [hak]; ring
  set r : ℕ → ℂ := fun k => s * (s + 1) *
    ∫ u in (ak k)..(ak k + 1), ((P2 (u - ak k) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) with hr
  have ht := tele_real 1 le_rfl (s.re + 1) (by linarith)
  have hrb : ∀ k, ‖r k‖ ≤ ‖s * (s + 1)‖ / (12 * (s.re + 1)) *
      ((((1:ℕ):ℝ) + k) ^ (-(s.re + 1)) - (((1:ℕ):ℝ) + (k+1:ℕ)) ^ (-(s.re + 1))) := by
    intro k
    rw [hr]; simp only
    rw [norm_mul]
    have hb := emR_bound (ak k) (hakp k) s h0
    rw [hak1 k]
    calc ‖s * (s + 1)‖ * ‖∫ u in (ak k)..(ak k + 1), ((P2 (u - ak k) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ ‖s * (s + 1)‖ * (((ak k) ^ (-(s.re + 1)) - (ak k + 1) ^ (-(s.re + 1))) / (12 * (s.re + 1))) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by simp only [hak]; ring
  have hrs : Summable r := Summable.of_norm_bounded (ht.1.mul_left _) hrb
  have hes := emTail_summable 1 le_rfl s h0 h1
  have hsplit : ∀ k : ℕ, emD (((1:ℕ):ℝ) + (k:ℝ)) s = mainD (ak k) s + r k := fun k => by
    show emD (ak k) s = _
    rw [emD_second (ak k) (hakp k) s h1]
  have hms : Summable (fun k => mainD (ak k) s) := by
    have := hes.sub hrs
    refine this.congr (fun k => ?_)
    simp only [hsplit k]; ring
  set f : ℕ → ℂ := fun k => (1/2) * ((ak k : ℝ) : ℂ) ^ (-s) - s / 12 * ((ak k : ℝ) : ℂ) ^ (-s - 1) with hf
  have hmf : ∀ k, mainD (ak k) s = f k - f (k + 1) := by
    intro k
    have e : ak (k + 1) = ak k + 1 := by simp [hak]; ring
    rw [hf]; simp only; rw [e]; unfold mainD; ring
  have hf0 : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have t1 := rpow_tend_zero 1 le_rfl s.re h0
    have t2 := rpow_tend_zero 1 le_rfl (s.re + 1) (by linarith)
    have hb : ∀ k, ‖f k‖ ≤ 1/2 * (((1:ℕ):ℝ) + k) ^ (-s.re) + ‖s‖ / 12 * (((1:ℕ):ℝ) + k) ^ (-(s.re + 1)) := by
      intro k
      rw [hf]; simp only
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hakp k),
        Complex.norm_cpow_eq_rpow_re_of_pos (hakp k)]
      have e1 : (-s).re = -s.re := by simp
      have e2 : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [e1, e2]
      simp [hak]
    have hl : Filter.Tendsto (fun k : ℕ => 1/2 * (((1:ℕ):ℝ) + k) ^ (-s.re) + ‖s‖ / 12 * (((1:ℕ):ℝ) + k) ^ (-(s.re + 1)))
        Filter.atTop (nhds 0) := by
      have := (t1.const_mul (1/2)).add (t2.const_mul (‖s‖ / 12))
      simpa using this
    exact squeeze_zero_norm hb hl
  have htele : ∑' k, mainD (ak k) s = 1/2 - s/12 := by
    rw [show (fun k => mainD (ak k) s) = (fun k => f k - f (k + 1)) from funext hmf]
    rw [tele_tsum f 0 (by rw [← show (fun k => mainD (ak k) s) = (fun k => f k - f (k + 1)) from funext hmf]; exact hms) hf0]
    rw [hf]; simp [hak]
  have hT : ∑' k : ℕ, emD (((1:ℕ):ℝ) + k) s = (1/2 - s/12) + ∑' k, r k := by
    rw [show (fun k : ℕ => emD (((1:ℕ):ℝ) + k) s) = (fun k => mainD (ak k) s + r k) from funext hsplit]
    rw [hms.tsum_add hrs, htele]
  have e := zeta_euler_maclaurin 1 le_rfl s h0 h1
  rw [hT] at e
  have hS : ∑ n ∈ Finset.range 1, 1 / ((n : ℂ) + 1) ^ s + ((1:ℕ) : ℂ) ^ (1 - s) / (s - 1) = 1 + 1 / (s - 1) := by
    simp
  rw [hS] at e
  have hR : riemannZeta s - (1/2 + 1/(s - 1) + s/12) = -∑' k, r k := by
    rw [e]; ring
  rw [hR, norm_neg]
  refine (norm_tsum_le_tsum_norm (Summable.of_norm_bounded (ht.1.mul_left _) hrb |>.norm)).trans ?_
  refine (Summable.tsum_le_tsum hrb hrs.norm (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]
  simp

theorem P277 (x u : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) (hu0 : 0 ≤ u) (hu1 : u ≤ 76729/10000) :
    0 < 1377/8 + 647*u/16 - u^2/2 - u^3 + x*(1863/4 + 81*u) + x^2*(513 + 109*u/2 - 2*u^2)
      + x^3*(294 + 12*u) + x^4*(90 - u) + 12*x^5 := by
  have a1 : u^2 ≤ 76729/10000 * u := by nlinarith
  have a2 : u^3 ≤ (76729/10000)^2 * u := by
    have : u^3 = u * u^2 := by ring
    rw [this]
    have : u * u^2 ≤ u * (76729/10000 * u) := mul_le_mul_of_nonneg_left a1 hu0
    nlinarith
  have hx2 : 0 ≤ x^2 := by positivity
  have hx3 : 0 ≤ x^3 := by positivity
  have hx4 : 0 ≤ x^4 := by positivity
  have hx5 : 0 ≤ x^5 := by positivity
  have a3 : x^2 * u^2 ≤ x^2 * (76729/10000 * u) := mul_le_mul_of_nonneg_left a1 hx2
  have a4 : x^4 * u ≤ x^4 * (76729/10000) := mul_le_mul_of_nonneg_left hu1 hx4
  have b1 : 0 ≤ x * u := mul_nonneg hx0 hu0
  have b2 : 0 ≤ x^2 * u := mul_nonneg hx2 hu0
  have b3 : 0 ≤ x^3 * u := mul_nonneg hx3 hu0
  nlinarith

/-- THE SHOT: ζ(s) ≠ 0 for 1/2 ≤ Re s < 1, |Im s| ≤ 277/100. -/
theorem zeta_ne_zero_low_277 (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re < 1) (h3 : |s.im| ≤ 277/100) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have hb := zeta_second_order_one s h0 hs1
  rw [hz, zero_sub, norm_neg] at hb
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hB : (1/2 + 1/(s - 1) + s/12 : ℂ) = (s + 2) * (s + 3) / (12 * (s - 1)) := by
    field_simp; ring
  rw [hB, norm_div, norm_mul, norm_mul] at hb
  have hn1 : 0 < ‖s - 1‖ := norm_pos_iff.2 hs1'
  have h12 : ‖(12:ℂ)‖ = 12 := by norm_num
  rw [h12, norm_mul] at hb
  rw [div_le_div_iff₀ (by positivity) (by linarith)] at hb
  -- hb : ‖s+2‖*‖s+3‖ * (12 (σ+1)) ≤ ‖s‖*‖s+1‖ * (12 ‖s-1‖)
  have hk : (s.re + 1) * (‖s + 2‖ * ‖s + 3‖) ≤ ‖s‖ * ‖s + 1‖ * ‖s - 1‖ := by nlinarith
  have hp : 0 ≤ (s.re + 1) * (‖s + 2‖ * ‖s + 3‖) := by positivity
  have hsq := pow_le_pow_left₀ hp hk 2
  have q0 : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have q1 : ‖s + 1‖ ^ 2 = (s.re + 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have q2 : ‖s + 2‖ ^ 2 = (s.re + 2) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have q3 : ‖s + 3‖ ^ 2 = (s.re + 3) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have qm : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hL : ((s.re + 1) * (‖s + 2‖ * ‖s + 3‖)) ^ 2 =
      (s.re + 1) ^ 2 * (((s.re + 2) ^ 2 + s.im ^ 2) * ((s.re + 3) ^ 2 + s.im ^ 2)) := by
    rw [mul_pow, mul_pow, q2, q3]
  have hR : (‖s‖ * ‖s + 1‖ * ‖s - 1‖) ^ 2 =
      (s.re ^ 2 + s.im ^ 2) * ((s.re + 1) ^ 2 + s.im ^ 2) * ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [mul_pow, mul_pow, q0, q1, qm]
  rw [hL, hR] at hsq
  have hu1 : s.im ^ 2 ≤ 76729/10000 := by
    have := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2; nlinarith
  have hP := P277 (s.re - 1/2) (s.im ^ 2) (by linarith) (by linarith) (sq_nonneg _) hu1
  have hid : (s.re + 1) ^ 2 * (((s.re + 2) ^ 2 + s.im ^ 2) * ((s.re + 3) ^ 2 + s.im ^ 2))
      - (s.re ^ 2 + s.im ^ 2) * ((s.re + 1) ^ 2 + s.im ^ 2) * ((s.re - 1) ^ 2 + s.im ^ 2)
      = 1377/8 + 647*(s.im^2)/16 - (s.im^2)^2/2 - (s.im^2)^3 + (s.re - 1/2)*(1863/4 + 81*(s.im^2))
        + (s.re - 1/2)^2*(513 + 109*(s.im^2)/2 - 2*(s.im^2)^2) + (s.re - 1/2)^3*(294 + 12*(s.im^2))
        + (s.re - 1/2)^4*(90 - (s.im^2)) + 12*(s.re - 1/2)^5 := by ring
  linarith

theorem zeta_second_order (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1))‖
      ≤ ‖s * (s + 1)‖ / (12 * (s.re + 1)) * (N : ℝ) ^ (-(s.re + 1)) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set ak : ℕ → ℝ := fun k => (N:ℝ) + (k:ℝ) with hak
  have hakp : ∀ k, 0 < ak k := fun k => by simp only [hak]; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); linarith
  have hak1 : ∀ k : ℕ, (N:ℝ) + ((k+1 : ℕ):ℝ) = ak k + 1 := fun k => by simp [hak]; ring
  set r : ℕ → ℂ := fun k => s * (s + 1) *
    ∫ u in (ak k)..(ak k + 1), ((P2 (u - ak k) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) with hr
  have ht := tele_real N hN (s.re + 1) (by linarith)
  have hrb : ∀ k, ‖r k‖ ≤ ‖s * (s + 1)‖ / (12 * (s.re + 1)) *
      (((N:ℝ) + k) ^ (-(s.re + 1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(s.re + 1))) := by
    intro k
    rw [hr]; simp only
    rw [norm_mul]
    have hb := emR_bound (ak k) (hakp k) s h0
    rw [hak1 k]
    calc ‖s * (s + 1)‖ * ‖∫ u in (ak k)..(ak k + 1), ((P2 (u - ak k) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ ‖s * (s + 1)‖ * (((ak k) ^ (-(s.re + 1)) - (ak k + 1) ^ (-(s.re + 1))) / (12 * (s.re + 1))) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = _ := by simp only [hak]; ring
  have hrs : Summable r := Summable.of_norm_bounded (ht.1.mul_left _) hrb
  have hes := emTail_summable N hN s h0 h1
  have hsplit : ∀ k : ℕ, emD ((N:ℝ) + (k:ℝ)) s = mainD (ak k) s + r k := fun k => by
    show emD (ak k) s = _
    rw [emD_second (ak k) (hakp k) s h1]
  have hms : Summable (fun k => mainD (ak k) s) := by
    have := hes.sub hrs
    refine this.congr (fun k => ?_)
    simp only [hsplit k]; ring
  set f : ℕ → ℂ := fun k => (1/2) * ((ak k : ℝ) : ℂ) ^ (-s) - s / 12 * ((ak k : ℝ) : ℂ) ^ (-s - 1) with hf
  have hmf : ∀ k, mainD (ak k) s = f k - f (k + 1) := by
    intro k
    have e : ak (k + 1) = ak k + 1 := by simp [hak]; ring
    rw [hf]; simp only; rw [e]; unfold mainD; ring
  have hf0 : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have t1 := rpow_tend_zero N hN s.re h0
    have t2 := rpow_tend_zero N hN (s.re + 1) (by linarith)
    have hb : ∀ k, ‖f k‖ ≤ 1/2 * ((N:ℝ) + k) ^ (-s.re) + ‖s‖ / 12 * ((N:ℝ) + k) ^ (-(s.re + 1)) := by
      intro k
      rw [hf]; simp only
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (hakp k),
        Complex.norm_cpow_eq_rpow_re_of_pos (hakp k)]
      have e1 : (-s).re = -s.re := by simp
      have e2 : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [e1, e2]
      simp [hak]
    have hl : Filter.Tendsto (fun k : ℕ => 1/2 * ((N:ℝ) + k) ^ (-s.re) + ‖s‖ / 12 * ((N:ℝ) + k) ^ (-(s.re + 1)))
        Filter.atTop (nhds 0) := by
      have := (t1.const_mul (1/2)).add (t2.const_mul (‖s‖ / 12))
      simpa using this
    exact squeeze_zero_norm hb hl
  have hf0v : f 0 = (N : ℂ) ^ (-s) / 2 - s / 12 * (N : ℂ) ^ (-s - 1) := by
    rw [hf]; simp only [hak]; push_cast; ring
  have htele : ∑' k, mainD (ak k) s = (N : ℂ) ^ (-s) / 2 - s / 12 * (N : ℂ) ^ (-s - 1) := by
    rw [show (fun k => mainD (ak k) s) = (fun k => f k - f (k + 1)) from funext hmf]
    rw [tele_tsum f 0 (by rw [← show (fun k => mainD (ak k) s) = (fun k => f k - f (k + 1)) from funext hmf]; exact hms) hf0]
    rw [hf0v, sub_zero]
  have hT : ∑' k : ℕ, emD ((N:ℝ) + k) s = ((N : ℂ) ^ (-s) / 2 - s / 12 * (N : ℂ) ^ (-s - 1)) + ∑' k, r k := by
    rw [show (fun k : ℕ => emD ((N:ℝ) + k) s) = (fun k => mainD (ak k) s + r k) from funext hsplit]
    rw [hms.tsum_add hrs, htele]
  have e := zeta_euler_maclaurin N hN s h0 h1
  rw [hT] at e
  have hR : riemannZeta s - (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N : ℂ) ^ (-s) / 2 + s / 12 * (N : ℂ) ^ (-s - 1)) = -∑' k, r k := by
    rw [e]; ring
  rw [hR, norm_neg]
  refine (norm_tsum_le_tsum_norm hrs.norm).trans ?_
  refine (Summable.tsum_le_tsum hrb hrs.norm (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]

#print axioms zeta_second_order
