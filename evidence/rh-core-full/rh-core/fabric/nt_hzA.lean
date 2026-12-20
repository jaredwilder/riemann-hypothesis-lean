import Mathlib
namespace EM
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

theorem rpow_tend_zero_x (x : ℝ) (hx : 0 < x) (σ : ℝ) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ => (x + k) ^ (-σ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (x + k)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop hσ).comp h1

theorem tele_real_x (x : ℝ) (hx : 0 < x) (σ : ℝ) (hσ : 0 < σ) :
    Summable (fun k : ℕ => (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) ∧
    ∑' k : ℕ, ((x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) = x ^ (-σ) := by
  have hnn : ∀ k : ℕ, 0 ≤ (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ) := by
    intro k
    have : (x + (k+1:ℕ)) ^ (-σ) ≤ (x + k) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
    linarith
  have hsum : Summable (fun k : ℕ => (x + k) ^ (-σ) - (x + (k+1:ℕ)) ^ (-σ)) := by
    apply summable_of_sum_range_le hnn (c := x ^ (-σ))
    intro n
    have := Finset.sum_range_sub' (fun k : ℕ => (x + k) ^ (-σ)) n
    rw [this]
    simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
    positivity
  refine ⟨hsum, ?_⟩
  have := tele_tsum (fun k : ℕ => (x + k) ^ (-σ)) 0 hsum (rpow_tend_zero_x x hx σ hσ)
  simpa using this

noncomputable def hTail (x : ℝ) (s : ℂ) : ℂ := ∑' k : ℕ, emD (x + k) s

theorem emD_shift_bound_x (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emD (x + k) s‖ ≤ ‖s‖ / s.re * ((x + k) ^ (-s.re) - (x + (k+1:ℕ)) ^ (-s.re)) := by
  have h := emD_bound_tele (x + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show x + (k + 1) = x + k + 1 by ring]
  field_simp

theorem hTail_summable (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emD (x + k) s) :=
  Summable.of_norm_bounded ((tele_real_x x hx s.re hs0).1.mul_left (‖s‖ / s.re))
    (emD_shift_bound_x x hx s hs0 hs)

theorem hTail_bound (x : ℝ) (hx : 0 < x) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖hTail x s‖ ≤ ‖s‖ * x ^ (-s.re) / s.re := by
  have ht := tele_real_x x hx s.re hs0
  unfold hTail
  refine (norm_tsum_le_tsum_norm (hTail_summable x hx s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emD_shift_bound_x x hx s hs0 hs) (hTail_summable x hx s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2]; ring

noncomputable def hMain (x : ℝ) (s : ℂ) : ℂ :=
  ((x:ℝ):ℂ) ^ (-s) + ((x:ℝ):ℂ) ^ (1 - s) / (s - 1) - hTail x s

theorem hurwitz_of_one_lt (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = hMain x s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hH := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le, hx1⟩ hs
  set f : ℕ → ℂ := fun n => 1 / ((n:ℂ) + (x:ℂ)) ^ s with hf
  have hfs : Summable f := hH.summable
  have hz : HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = f 0 + ∑' k, f (k + 1) := by
    rw [← hH.tsum_eq]; exact hfs.tsum_eq_zero_add
  set B : ℕ → ℂ := fun k => (((x + k + 1 : ℝ)) : ℂ) ^ (-s) with hB
  have hBf : ∀ k : ℕ, B k = f (k + 1) := by
    intro k
    simp only [hB, hf]
    rw [Complex.cpow_neg]; push_cast; rw [one_div]; ring_nf
  have hBs : Summable B := ((summable_nat_add_iff 1).2 hfs).congr (fun k => (hBf k).symm)
  set g : ℕ → ℂ := fun k => (((x + k : ℝ)) : ℂ) ^ (1 - s) / (s - 1) with hg
  have hD : ∀ k : ℕ, emD (x + k) s = (g k - g (k+1)) - B k := by
    intro k
    simp only [emD, hg, hB]
    push_cast
    rw [sub_div]; ring_nf
  have hDs := hTail_summable x hx0 s hs0 hs1
  have hAs : Summable (fun k => g k - g (k+1)) :=
    (hDs.add hBs).congr (fun k => by rw [hD k]; ring)
  have hgt : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : ∀ k : ℕ, ‖g k‖ = (x + k) ^ (-(s.re - 1)) / ‖s - 1‖ := by
      intro k
      simp only [hg]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      congr 2; simp
    simp_rw [e]
    have := (rpow_tend_zero_x x hx0 (s.re - 1) (by linarith)).div_const ‖s - 1‖
    simpa using this
  have hA := tele_tsum g 0 hAs hgt
  have hT : hTail x s = (∑' k, (g k - g (k+1))) - ∑' k, B k := by
    unfold hTail
    rw [← hAs.tsum_sub hBs]
    exact tsum_congr hD
  have hBsum : ∑' k, B k = ∑' k, f (k + 1) := tsum_congr hBf
  unfold hMain
  rw [hT, hA, hBsum, hz]
  have hf0 : f 0 = ((x:ℝ):ℂ) ^ (-s) := by
    simp only [hf]; rw [Complex.cpow_neg]; simp
  rw [hf0]
  simp only [hg, sub_zero]
  push_cast
  simp only [add_zero]
  ring

theorem emD_diffAt (x : ℝ) (hx : 0 < x) (s : ℂ) (hs1 : s ≠ 1) : DifferentiableAt ℂ (emD x) s := by
  have hpos1 : (0:ℝ) < x + 1 := by linarith
  unfold emD
  apply DifferentiableAt.sub
  · refine DifferentiableAt.div ?_ (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hs1)
    · apply DifferentiableAt.sub
      · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl (by exact_mod_cast hx.ne'))
      · exact ((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl (by exact_mod_cast hpos1.ne'))
  · exact (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hpos1.ne'))

theorem hTail_diff_ge1 (y : ℝ) (hy : 1 ≤ y) :
    DifferentiableOn ℂ (hTail y) ({s : ℂ | 0 < s.re} \ {1}) := by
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
  have hd : DifferentiableOn ℂ (hTail y) U := by
    apply differentiableOn_tsum_of_summable_norm hsum
    · intro k s hs
      exact (emD_diffAt (y + k) (by positivity) s hs.2).differentiableWithinAt
    · exact hU
    · intro k s hs
      have hsre : δ < s.re := hs.1.1
      have hR : ‖s‖ < R := hs.1.2
      have hpos : (0:ℝ) < y + k := by positivity
      refine (emD_bound_pt (y + k) hpos s (by linarith) hs.2).trans ?_
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have e1 : (y + k) ^ (-(s.re + 1)) ≤ (y + k) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have e2 : (y + k) ^ (-(δ + 1)) ≤ ((k:ℝ) + 1) ^ (-(δ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hp : 0 ≤ (y + k) ^ (-(s.re + 1)) := by positivity
      calc ‖s‖ * (y + k) ^ (-(s.re + 1)) ≤ R * (y + k) ^ (-(s.re + 1)) := by gcongr
        _ ≤ R * ((k:ℝ) + 1) ^ (-(δ + 1)) := by
          have : 0 ≤ R := le_trans (norm_nonneg _) hR.le
          gcongr; exact e1.trans e2
  exact ((hd z hzU).differentiableAt (hU.mem_nhds hzU)).differentiableWithinAt

theorem hTail_diff (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    DifferentiableOn ℂ (hTail x) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hsplit : Set.EqOn (fun s => emD x s + hTail (x + 1) s) (hTail x) ({s : ℂ | 0 < s.re} \ {1}) := by
    intro s hs
    show emD x s + hTail (x + 1) s = hTail x s
    unfold hTail
    rw [(hTail_summable x hx0 s hs.1 hs.2).tsum_eq_zero_add]
    congr 1
    · simp
    · exact tsum_congr (fun k => by push_cast; ring_nf)
  refine DifferentiableOn.congr ?_ hsplit.symm
  intro z hz
  exact ((emD_diffAt x hx0 z hz.2).add ((hTail_diff_ge1 (x + 1) (by linarith) z hz).differentiableAt
    (hU.mem_nhds hz))).differentiableWithinAt

/-- Euler–Maclaurin continuation of the Hurwitz zeta function on Re s > 0, s ≠ 1. -/
theorem hurwitz_em (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s = hMain x s := by
  have hU : IsOpen ({s : ℂ | 0 < s.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hx0' : ((x:ℝ):ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hg : AnalyticOnNhd ℂ (hMain x) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    have dA : DifferentiableAt ℂ (fun s : ℂ => ((x:ℝ):ℂ) ^ (-s)) z :=
      differentiableAt_id.neg.const_cpow (Or.inl hx0')
    have dP : DifferentiableAt ℂ (fun s : ℂ => ((x:ℝ):ℂ) ^ (1 - s) / (s - 1)) z :=
      (((differentiableAt_const _).sub differentiableAt_id).const_cpow (Or.inl hx0')).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.2 hz1)
    have dT : DifferentiableAt ℂ (hTail x) z :=
      (hTail_diff x hx0 hx1 z hz).differentiableAt (hU.mem_nhds hz)
    exact ((dA.add dP).sub dT).differentiableWithinAt
  have hf : AnalyticOnNhd ℂ (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) ({s : ℂ | 0 < s.re} \ {1}) := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (HurwitzZeta.differentiableAt_hurwitzZeta _ hz.2).differentiableWithinAt
  have hev : Filter.EventuallyEq (nhds (2:ℂ)) (HurwitzZeta.hurwitzZeta (x : UnitAddCircle)) (hMain x) := by
    have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
      (Complex.continuous_re.tendsto (2 : ℂ)).eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
    filter_upwards [this] with z hz
    exact hurwitz_of_one_lt x hx0 hx1 z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg halfplane_ne_one_preconnected
    (show (2:ℂ) ∈ ({s : ℂ | 0 < s.re} \ {1}) from ⟨by simp, by norm_num⟩) hev ⟨h0, h1⟩

theorem hurwitz_growth (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖HurwitzZeta.hurwitzZeta (x : UnitAddCircle) s‖ ≤
      x ^ (-s.re) * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  rw [hurwitz_em x hx0 hx1 s h0 h1, hMain]
  have hT := hTail_bound x hx0 s h0 h1
  have hA : ‖((x:ℝ):ℂ) ^ (-s)‖ = x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]; simp
  have hB : ‖((x:ℝ):ℂ) ^ (1 - s)‖ = x * x ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    rw [show (1 - s).re = 1 + -s.re by simp; ring, Real.rpow_add hx0, Real.rpow_one]
  have hxp : 0 < x ^ (-s.re) := Real.rpow_pos_of_pos hx0 _
  have hs1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hC : ‖((x:ℝ):ℂ) ^ (1 - s) / (s - 1)‖ ≤ x ^ (-s.re) * (1 / ‖s - 1‖) := by
    rw [norm_div, hB, mul_one_div]
    exact div_le_div_of_nonneg_right (by nlinarith) hs1.le
  calc ‖((x:ℝ):ℂ) ^ (-s) + ((x:ℝ):ℂ) ^ (1 - s) / (s - 1) - hTail x s‖
      ≤ ‖((x:ℝ):ℂ) ^ (-s)‖ + ‖((x:ℝ):ℂ) ^ (1 - s) / (s - 1)‖ + ‖hTail x s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ x ^ (-s.re) + x ^ (-s.re) * (1 / ‖s - 1‖) + ‖s‖ * x ^ (-s.re) / s.re := by
        rw [hA]; linarith
    _ = x ^ (-s.re) * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by ring

end EM

open Complex in
/-- Growth of every Dirichlet L-function on Re s > 0, s ≠ 1. -/
theorem L_growth_raw {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) (h0 : 0 < s.re)
    (h1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * (1 + 1 / ‖s - 1‖ + ‖s‖ / s.re) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (0:ℝ) < N := by linarith
  set G : ℝ := 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re with hG
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hj : ∀ j : ZMod N, ‖HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (N:ℝ) ^ s.re * G := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      rw [map_zero, show (0 : UnitAddCircle) = ((1:ℝ) : UnitAddCircle) from
        (AddCircle.coe_period (p := (1:ℝ))).symm]
      refine (EM.hurwitz_growth 1 one_pos le_rfl s h0 h1).trans ?_
      rw [Real.one_rpow, one_mul]
      exact le_mul_of_one_le_left hG0 (Real.one_le_rpow hN h0.le)
    · rw [ZMod.toAddCircle_apply]
      have hv : 0 < j.val := by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · exact absurd ((ZMod.val_eq_zero j).mp h) hj0
        · exact h
      have hvN : j.val < N := ZMod.val_lt j
      have hx0 : (0:ℝ) < (j.val:ℝ) / N := by positivity
      have hx1 : (j.val:ℝ) / N ≤ 1 := by
        rw [div_le_one hN0]; exact_mod_cast hvN.le
      refine (EM.hurwitz_growth _ hx0 hx1 s h0 h1).trans ?_
      apply mul_le_mul_of_nonneg_right _ hG0
      rw [Real.rpow_neg hx0.le, ← Real.inv_rpow hx0.le]
      apply Real.rpow_le_rpow (by positivity) _ h0.le
      rw [inv_div, div_le_iff₀ (by exact_mod_cast hv)]
      have : (1:ℝ) ≤ j.val := by exact_mod_cast hv
      nlinarith
  show ‖ZMod.LFunction (⇑χ) s‖ ≤ _
  unfold ZMod.LFunction
  rw [norm_mul]
  have hNs : ‖(N:ℂ) ^ (-s)‖ = (N:ℝ) ^ (-s.re) := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hN0]; simp
  rw [hNs]
  have hsum : ‖∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤
      N * ((N:ℝ) ^ s.re * G) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ (Finset.univ : Finset (ZMod N)),
        ‖χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖ ≤ (N:ℝ) ^ s.re * G := by
      intro j _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ j)).trans (hj j)
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp : (N:ℝ) ^ (-s.re) * (N:ℝ) ^ s.re = 1 := by
    rw [← Real.rpow_add hN0]; simp
  calc (N:ℝ) ^ (-s.re) * ‖∑ j : ZMod N, χ j * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) s‖
      ≤ (N:ℝ) ^ (-s.re) * (N * ((N:ℝ) ^ s.re * G)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = N * G := by rw [show (N:ℝ) ^ (-s.re) * (N * ((N:ℝ) ^ s.re * G)) =
          N * G * ((N:ℝ) ^ (-s.re) * (N:ℝ) ^ s.re) by ring, hp, mul_one]

#print axioms EM.hurwitz_em
#print axioms L_growth_raw
