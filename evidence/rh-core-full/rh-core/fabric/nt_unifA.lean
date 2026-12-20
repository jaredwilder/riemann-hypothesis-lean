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

open Complex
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

section NT
open Complex

noncomputable def bprod (zs : List ℂ) (s0 : ℂ) (R : ℝ) (w : ℂ) : ℂ :=
  (zs.map (fun ρ => ((R:ℂ)^2 - starRingEnd ℂ (ρ - s0) * (w - s0)))).prod

lemma bprod_cons (a : ℂ) (zs : List ℂ) (s0 : ℂ) (R : ℝ) (w : ℂ) :
    bprod (a :: zs) s0 R w = ((R:ℂ)^2 - starRingEnd ℂ (a - s0) * (w - s0)) * bprod zs s0 R w := by
  simp [bprod]

lemma bprod_diff (zs : List ℂ) (s0 : ℂ) (R : ℝ) : Differentiable ℂ (bprod zs s0 R) := by
  induction zs with
  | nil =>
    have : bprod [] s0 R = fun _ => (1:ℂ) := by funext w; simp [bprod]
    rw [this]; exact differentiable_const _
  | cons a zs ih =>
    have : bprod (a :: zs) s0 R =
        fun w => ((R:ℂ)^2 - starRingEnd ℂ (a - s0) * (w - s0)) * bprod zs s0 R w := by
      funext w; exact bprod_cons a zs s0 R w
    rw [this]
    exact ((differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_id.sub (differentiable_const _)))).mul ih

lemma bfac_norm (a s0 u : ℂ) (R : ℝ) (hu : ‖u - s0‖ = R) :
    ‖(R:ℂ)^2 - starRingEnd ℂ (a - s0) * (u - s0)‖ = R * ‖u - a‖ := by
  have hR2 : (R:ℂ)^2 = (u - s0) * starRingEnd ℂ (u - s0) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; push_cast; ring
  have e : (R:ℂ)^2 - starRingEnd ℂ (a - s0) * (u - s0) = (u - s0) * starRingEnd ℂ (u - a) := by
    rw [hR2, map_sub, map_sub, map_sub]; ring
  rw [e, norm_mul, Complex.norm_conj, hu]

lemma bprod_sphere (zs : List ℂ) (s0 u : ℂ) (R : ℝ) (hu : ‖u - s0‖ = R) :
    ‖bprod zs s0 R u‖ = R ^ zs.length * ‖zprod zs u‖ := by
  induction zs with
  | nil => simp [bprod, zprod]
  | cons a zs ih =>
    rw [bprod_cons, zprod_cons, norm_mul, norm_mul, ih, bfac_norm a s0 u R hu, List.length_cons,
      pow_succ]
    ring

lemma bprod_center (zs : List ℂ) (s0 : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ‖bprod zs s0 R s0‖ = R ^ (2 * zs.length) := by
  induction zs with
  | nil => simp [bprod]
  | cons a zs ih =>
    rw [bprod_cons, norm_mul, ih, sub_self, mul_zero, sub_zero, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR, List.length_cons]
    ring

/-- Jensen's count (Blaschke form): only r < R is needed. -/
theorem jensen_len {f h : ℂ → ℂ} {s0 : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf0 : f s0 ≠ 0) (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖)
    (zs : List ℂ) (hz : ∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r) (hd : Differentiable ℂ h)
    (hfac : ∀ w, f w = zprod zs w * h w) : (R / r) ^ zs.length ≤ Real.exp M := by
  have hR : 0 < R := by linarith
  have hs0R : s0 ∈ Metric.closedBall s0 R := Metric.mem_closedBall_self hR.le
  have hmax : ‖bprod zs s0 R s0 * h s0‖ ≤ R ^ zs.length * (Real.exp M * ‖f s0‖) := by
    have hdc : DiffContOnCl ℂ (fun w => bprod zs s0 R w * h w) (Metric.ball s0 R) :=
      ((bprod_diff zs s0 R).mul hd).diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun w => bprod zs s0 R w * h w)
      Metric.isBounded_ball hdc ?_ (by rw [closure_ball s0 hR.ne']; exact hs0R)
    intro u hu
    rw [frontier_ball s0 hR.ne'] at hu
    have huR : u ∈ Metric.closedBall s0 R := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_eq_norm] at hu
    have hfu := hb u huR
    show ‖bprod zs s0 R u * h u‖ ≤ _
    rw [norm_mul, bprod_sphere zs s0 u R hu, mul_assoc, ← norm_mul, ← hfac u]
    exact mul_le_mul_of_nonneg_left hfu (pow_nonneg hR.le _)
  have hgs0 : ‖bprod zs s0 R s0 * h s0‖ = R ^ (2 * zs.length) * ‖h s0‖ := by
    rw [norm_mul, bprod_center zs s0 R hR.le]
  have hfs0 : ‖f s0‖ ≤ r ^ zs.length * ‖h s0‖ := by
    rw [hfac s0, norm_mul]
    exact mul_le_mul_of_nonneg_right (zprod_norm_le_pow zs s0 r hr.le
      (fun ρ hρ => by rw [norm_sub_rev]; exact hz ρ hρ)) (norm_nonneg _)
  have hh0 : 0 < ‖h s0‖ := by
    apply norm_pos_iff.mpr; intro h0; apply hf0; rw [hfac s0, h0, mul_zero]
  have hRn : 0 < R ^ zs.length := pow_pos hR _
  have hrn : 0 < r ^ zs.length := pow_pos hr _
  have key : R ^ (2 * zs.length) * ‖h s0‖ ≤
      R ^ zs.length * (Real.exp M * (r ^ zs.length * ‖h s0‖)) := by
    rw [← hgs0]; refine hmax.trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfs0 (Real.exp_pos M).le) hRn.le
  have e2 : R ^ (2 * zs.length) = R ^ zs.length * R ^ zs.length := by rw [two_mul, pow_add]
  rw [e2] at key
  have k2 : R ^ zs.length ≤ Real.exp M * r ^ zs.length := by
    have : (R ^ zs.length * ‖h s0‖) * R ^ zs.length ≤
        (R ^ zs.length * ‖h s0‖) * (Real.exp M * r ^ zs.length) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [div_pow, div_le_iff₀ hrn]; exact k2

/-- Weierstrass division on a disk with Jensen's length bound; only r2 < R needed. -/
theorem factor_jensen {f : ℂ → ℂ} {s0 : ℂ} {r2 R M : ℝ} (hr2 : 0 < r2) (h2R : r2 < R)
    (hf : Differentiable ℂ f) (hf0 : f s0 ≠ 0)
    (hb : ∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) :
    ∃ zs : List ℂ, ∃ h : ℂ → ℂ, (∀ ρ ∈ zs, ‖ρ - s0‖ ≤ r2) ∧ Differentiable ℂ h ∧
      (∀ w ∈ Metric.closedBall s0 r2, h w ≠ 0) ∧ (∀ w, f w = zprod zs w * h w) ∧
      (R / r2) ^ zs.length ≤ Real.exp M := by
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
  have hq1 : 1 < R / r2 := by rw [lt_div_iff₀ hr2]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Real.exp M) hq1
  rcases step n with ⟨zs, h, hl, hz, hd, hfac⟩ | ⟨zs, h, hz, hd, hne, hfac⟩
  · exfalso
    have := jensen_len hr2 h2R hf0 hb zs hz hd hfac
    rw [hl] at this; linarith
  · exact ⟨zs, h, hz, hd, hne, hfac, jensen_len hr2 h2R hf0 hb zs hz hd hfac⟩


end NT

theorem nt_norm_Gamma_le {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem nt_Gamma_le_two {x : ℝ} (hx : 2 ≤ x) :
    Real.Gamma x ≤ Real.exp ((x + 1) * Real.log (x + 1)) := by
  have hxn : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hn1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hmono : Real.Gamma x ≤ Real.Gamma ((⌈x⌉₊ : ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.mpr hx)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at hmono
  have hf : ((⌈x⌉₊).factorial : ℝ) ≤ (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ := by
    exact_mod_cast Nat.factorial_le_pow ⌈x⌉₊
  have hp : (⌈x⌉₊ : ℝ) ^ ⌈x⌉₊ ≤ (x + 1) ^ ⌈x⌉₊ := pow_le_pow_left₀ (by positivity) hn1.le _
  have he : (x + 1) ^ ⌈x⌉₊ = Real.exp (⌈x⌉₊ * Real.log (x + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hl : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hE : Real.exp (⌈x⌉₊ * Real.log (x + 1)) ≤ Real.exp ((x + 1) * Real.log (x + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn1.le hl)
  linarith

theorem nt_Gamma_le {x : ℝ} (hx : 1/4 ≤ x) :
    Real.Gamma x ≤ 4 * Real.exp ((x + 3) * Real.log (x + 3)) := by
  have h1 : Real.Gamma (x + 2) = (x + 1) * (x * Real.Gamma x) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (by linarith),
      Real.Gamma_add_one (by linarith)]
  have h2 := nt_Gamma_le_two (x := x + 2) (by linarith)
  rw [show x + 2 + 1 = x + 3 by ring, h1] at h2
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < x)
  have h3 : 1/4 ≤ x * (x + 1) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h3) hg.le]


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

section NTLL
open Complex
lemma L_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1 / ((192 * (N:ℝ) ^ 4) * |γ|) ≤
      ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hγ0 : 0 < |γ| := by linarith
  have hp := DirichletCharacter.norm_LFunction_product_ge_one χ (x := 1/2) (by norm_num) γ
  have e1 : (1:ℂ) + ((1/2:ℝ):ℂ) = (3/2:ℂ) := by push_cast; norm_num
  have e2 : (3/2:ℂ) + Complex.I * (γ:ℂ) = (3/2:ℂ) + (γ:ℂ) * Complex.I := by ring
  have e3 : (3/2:ℂ) + 2 * Complex.I * (γ:ℂ) =
      (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2, e3, norm_mul, norm_mul, norm_pow, norm_pow] at hp
  set u1 := ‖DirichletCharacter.LFunctionTrivChar N (3/2:ℂ)‖ with hu1
  set ℓ := ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ with hℓ
  set u2 := ‖DirichletCharacter.LFunction (χ ^ 2) ((3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I)‖
    with hu2
  have hu1b : u1 ≤ 4 * N := by
    have := L_growth_raw (1 : DirichletCharacter ℂ N) (3/2:ℂ) (by norm_num) (by norm_num)
    have n1 : ‖(3/2:ℂ) - 1‖ = 1/2 := by
      rw [show (3/2:ℂ) - 1 = ((1/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n2 : ‖(3/2:ℂ)‖ = 3/2 := by
      rw [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n3 : (3/2:ℂ).re = 3/2 := by norm_num
    rw [n1, n2, n3] at this
    rw [hu1]; linarith
  have hu2b : u2 ≤ 3 * N * |γ| := by
    set w : ℂ := (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I with hw
    have hwre : w.re = 3/2 := by simp [hw]
    have hw1 : w ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hwre] at this; norm_num at this
    have := L_growth_raw (χ ^ 2) w (by rw [hwre]; norm_num) hw1
    have hwm1 : 2 * |γ| ≤ ‖w - 1‖ := by
      have h1 := Complex.abs_im_le_norm (w - 1)
      have him : (w - 1).im = 2 * γ := by rw [hw]; simp
      rw [him, abs_mul, abs_two] at h1; exact h1
    have hnw : ‖w‖ ≤ 3/2 + 2 * |γ| := by
      rw [hw]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
    have a : 1 / ‖w - 1‖ ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 1 + 4/3 * |γ| := by
      rw [hwre, div_le_iff₀ (by norm_num)]; linarith
    have hNn : (0:ℝ) ≤ N := by linarith
    rw [hu2]
    calc ‖DirichletCharacter.LFunction (χ ^ 2) w‖ ≤ N * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re) := this
      _ ≤ N * (1 + 1/4 + (1 + 4/3 * |γ|)) := by
          apply mul_le_mul_of_nonneg_left _ hNn; linarith
      _ ≤ 3 * N * |γ| := by nlinarith
  have hu1n : 0 ≤ u1 := norm_nonneg _
  have hu2n : 0 ≤ u2 := norm_nonneg _
  have hℓn : 0 ≤ ℓ := norm_nonneg _
  have hX : 1 ≤ (192 * (N:ℝ) ^ 4) * |γ| := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    nlinarith
  have h4 : 1 ≤ ((192 * (N:ℝ) ^ 4) * |γ|) * ℓ ^ 4 := by
    have hp' : 1 ≤ u1 ^ 3 * ℓ ^ 4 * u2 := hp
    have a1 : u1 ^ 3 ≤ (4 * N) ^ 3 := pow_le_pow_left₀ hu1n hu1b 3
    have a2 : u1 ^ 3 * ℓ ^ 4 * u2 ≤ (4 * N) ^ 3 * ℓ ^ 4 * (3 * N * |γ|) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by positivity)) hu2b hu2n (by positivity)
    nlinarith
  by_cases hl1 : 1 ≤ ℓ
  · calc 1 / ((192 * (N:ℝ) ^ 4) * |γ|) ≤ 1 := by rw [div_le_one (by linarith)]; exact hX
      _ ≤ ℓ := hl1
  · have hl1' : ℓ < 1 := lt_of_not_ge hl1
    have hl4 : ℓ ^ 4 ≤ ℓ := by
      have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
      rw [this]
      exact mul_le_of_le_one_right hℓn (pow_le_one₀ hℓn hl1'.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith


end NTLL

section NTL2
open Complex

lemma nt_gammaR_bound (u : ℂ) (hu : 1/2 ≤ u.re) :
    ‖Complex.Gammaℝ u‖ ≤ 4 * Real.exp ((‖u‖ + 4) * Real.log (‖u‖ + 4)) := by
  rw [Complex.Gammaℝ_def]
  have hpi : ‖(Real.pi:ℂ) ^ (-u / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hΓ : ‖Complex.Gamma (u / 2)‖ ≤ 4 * Real.exp ((‖u‖ + 4) * Real.log (‖u‖ + 4)) := by
    have hr2 : (u / 2).re = u.re / 2 := by simp
    refine (nt_norm_Gamma_le (by rw [hr2]; linarith)).trans ?_
    rw [hr2]
    refine (nt_Gamma_le (by linarith)).trans ?_
    have hle : u.re / 2 ≤ ‖u‖ := by linarith [Complex.re_le_norm u]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (by linarith)
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
      (by linarith))) (by norm_num)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hpi).trans hΓ

lemma nt_gammaFactor_bound {N : ℕ} (ψ : DirichletCharacter ℂ N) (w : ℂ) (hw : 1/2 ≤ w.re) :
    ‖ψ.gammaFactor w‖ ≤ 4 * Real.exp ((‖w‖ + 5) * Real.log (‖w‖ + 5)) ∧ ψ.gammaFactor w ≠ 0 := by
  have ht := norm_nonneg w
  rcases ψ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    refine ⟨(nt_gammaR_bound w hw).trans ?_, Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)⟩
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (by linarith)
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
      (by linarith))) (by norm_num)
  · rw [ho.gammaFactor_def]
    have hu : 1/2 ≤ (w + 1).re := by simp; linarith
    refine ⟨(nt_gammaR_bound (w + 1) hu).trans ?_,
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)⟩
    have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := by
      have := norm_add_le w 1; rw [norm_one] at this; exact this
    have h0 := norm_nonneg (w + 1)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul (by linarith)
      (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
      (by linarith))) (by norm_num)

lemma nt_Lam_eq {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (w : ℂ) (hw : 1/2 ≤ w.re) :
    DirichletCharacter.completedLFunction ψ w =
      ψ.gammaFactor w * DirichletCharacter.LFunction ψ w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
  have hg := (nt_gammaFactor_bound ψ w hw).2
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inl hw0)]
  field_simp

lemma nt_log5 (t : ℝ) (ht : 0 ≤ t) : 1 ≤ Real.log (t + 5) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9; linarith

lemma nt_Lam_bound_half {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℂ, 1/2 ≤ w.re →
      ‖DirichletCharacter.completedLFunction ψ w‖ ≤
        K * Real.exp (2 * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (1:ℂ) (1/2)).exists_bound_of_continuousOn
    (DirichletCharacter.differentiable_completedLFunction hψ).continuous.continuousOn
  have hKp : 0 < max K2 (12 * (N:ℝ)) := lt_max_of_lt_right (by linarith)
  refine ⟨max K2 (12 * (N:ℝ)), hKp, fun w hw => ?_⟩
  have ht := norm_nonneg w
  have hl1 := nt_log5 ‖w‖ ht
  set P := (‖w‖ + 5) * Real.log (‖w‖ + 5) with hP
  have hP0 : 0 ≤ P := by positivity
  have hE1 : 1 ≤ Real.exp P := Real.one_le_exp hP0
  have hlin : ‖w‖ + 5 ≤ Real.exp P := by
    have : ‖w‖ + 5 ≤ P := by rw [hP]; nlinarith
    exact this.trans (by linarith [Real.add_one_le_exp P])
  have h2 : Real.exp (2 * P) = Real.exp P * Real.exp P := by rw [← Real.exp_add]; ring_nf
  rw [h2]
  by_cases hw1 : ‖w - 1‖ ≤ 1/2
  · have h3 := hK2 w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw1)
    have h4 : K2 ≤ max K2 (12 * (N:ℝ)) := le_max_left _ _
    have h5 : 1 ≤ Real.exp P * Real.exp P := by nlinarith
    nlinarith
  · push_neg at hw1
    have hw1' : w ≠ 1 := by rintro rfl; simp at hw1; norm_num at hw1
    rw [nt_Lam_eq ψ w hw, norm_mul]
    obtain ⟨hg, -⟩ := nt_gammaFactor_bound ψ w hw
    have hL := L_growth_raw ψ w (by linarith) hw1'
    have a : 1 / ‖w - 1‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 2 * ‖w‖ := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hL2 : ‖DirichletCharacter.LFunction ψ w‖ ≤ 3 * N * Real.exp P := by
      have : ‖DirichletCharacter.LFunction ψ w‖ ≤ N * (3 + 2 * ‖w‖) :=
        hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      nlinarith
    calc ‖ψ.gammaFactor w‖ * ‖DirichletCharacter.LFunction ψ w‖
        ≤ (4 * Real.exp P) * (3 * N * Real.exp P) := mul_le_mul hg hL2 (norm_nonneg _) (by positivity)
      _ = 12 * N * (Real.exp P * Real.exp P) := by ring
      _ ≤ max K2 (12 * (N:ℝ)) * (Real.exp P * Real.exp P) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

lemma nt_P_shift (t : ℝ) (ht : 0 ≤ t) :
    (t + 6) * Real.log (t + 6) ≤ 2 * ((t + 5) * Real.log (t + 5)) := by
  have hl1 := nt_log5 t ht
  have h1 : Real.log (t + 6) ≤ Real.log (6/5) + Real.log (t + 5) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (6/5:ℝ) ≤ 1/5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6/5); linarith
  have h3 : Real.log (t + 6) ≤ (6/5) * Real.log (t + 5) := by linarith
  calc (t + 6) * Real.log (t + 6) ≤ (t + 6) * ((6/5) * Real.log (t + 5)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
    _ ≤ 2 * ((t + 5) * Real.log (t + 5)) := by nlinarith

lemma nt_rootNumber_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) : χ.rootNumber ≠ 0 := by
  intro h0
  have hfe := hp.completedLFunction_one_sub (-1)
  rw [h0, mul_zero, zero_mul, show (1:ℂ) - (-1) = 2 by norm_num] at hfe
  have h2 : (1:ℝ) ≤ (2:ℂ).re := by norm_num
  rw [nt_Lam_eq χ 2 (by norm_num)] at hfe
  rcases mul_eq_zero.mp hfe with h | h
  · exact (nt_gammaFactor_bound χ 2 (by norm_num)).2 h
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h2 h

lemma nt_Lam_ne_of_one_le {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (hψ : ψ ≠ 1)
    (w : ℂ) (hw : 1 ≤ w.re) : DirichletCharacter.completedLFunction ψ w ≠ 0 := by
  rw [nt_Lam_eq ψ w (by linarith)]
  exact mul_ne_zero (nt_gammaFactor_bound ψ w (by linarith)).2
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) hw)

lemma nt_inv_ne {N : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : χ⁻¹ ≠ 1 := by
  intro h; apply hχ; rw [← inv_inv χ, h, inv_one]

lemma nt_Lam_zero_mem {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {s : ℂ} (h : DirichletCharacter.completedLFunction χ s = 0) :
    0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 := by
  have hlt : s.re < 1 := by
    by_contra hc
    exact nt_Lam_ne_of_one_le χ hχ s (le_of_not_gt hc) h
  have hpos : 0 < s.re := by
    by_contra hc
    have hfe := hp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [hfe] at h
    have hN0 : ((N:ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hpow : (N:ℂ) ^ (1 - s - 1/2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; tauto
    rcases mul_eq_zero.mp h with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact hpow h2
      · exact nt_rootNumber_ne χ hχ hp h2
    · exact nt_Lam_ne_of_one_le χ⁻¹ (nt_inv_ne χ hχ) (1 - s) (by simp; linarith) h1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hpos
  refine ⟨hpos, hlt, ?_⟩
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0), h, zero_div]

lemma nt_Lam_bound_all {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) :
    ∃ K B : ℝ, 0 < K ∧ 0 ≤ B ∧ ∀ w : ℂ, ‖DirichletCharacter.completedLFunction χ w‖ ≤
      K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
  obtain ⟨K1, hK1, h1⟩ := nt_Lam_bound_half χ hχ
  obtain ⟨K2, hK2, h2⟩ := nt_Lam_bound_half χ⁻¹ (nt_inv_ne χ hχ)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hlN : 0 ≤ Real.log N := Real.log_nonneg hN
  set ε := χ.rootNumber with hε
  have hKp : 0 < max K1 ((‖ε‖ + 1) * K2) := lt_max_of_lt_left hK1
  refine ⟨max K1 ((‖ε‖ + 1) * K2), 4 + Real.log N, hKp, by positivity, fun w => ?_⟩
  have ht := norm_nonneg w
  have hl1 := nt_log5 ‖w‖ ht
  set P := (‖w‖ + 5) * Real.log (‖w‖ + 5) with hP
  have hP0 : 0 ≤ P := by positivity
  by_cases hw : 1/2 ≤ w.re
  · refine (h1 w hw).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (by nlinarith))
      (by positivity) (by positivity)
  · push_neg at hw
    have hfe := hp.completedLFunction_one_sub (1 - w)
    rw [sub_sub_cancel] at hfe
    rw [hfe, norm_mul, norm_mul]
    have hre' : 1/2 ≤ (1 - w).re := by simp; linarith
    have hb2 := h2 (1 - w) hre'
    have hn1w : ‖1 - w‖ ≤ ‖w‖ + 1 := by
      have := norm_sub_le (1:ℂ) w; rw [norm_one] at this; linarith
    have hn0 := norm_nonneg (1 - w)
    have hPs := nt_P_shift ‖w‖ ht
    have hP1 : (‖1 - w‖ + 5) * Real.log (‖1 - w‖ + 5) ≤ (‖w‖ + 6) * Real.log (‖w‖ + 6) :=
      mul_le_mul (by linarith) (Real.log_le_log (by linarith) (by linarith))
        (Real.log_nonneg (by linarith)) (by linarith)
    have hb2' : ‖DirichletCharacter.completedLFunction χ⁻¹ (1 - w)‖ ≤ K2 * Real.exp (4 * P) :=
      hb2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK2.le)
    have hNp : ‖(N:ℂ) ^ (1 - w - 1/2)‖ ≤ Real.exp (Real.log N * P) := by
      rw [show (N:ℂ) = ((N:ℝ):ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith),
        Real.rpow_def_of_pos (by linarith)]
      apply Real.exp_le_exp.mpr
      have e : (1 - w - 1/2 : ℂ).re = 1/2 - w.re := by simp; ring
      rw [e]
      have h3 : 1/2 - w.re ≤ P := by
        have := Complex.abs_re_le_norm w; have := neg_abs_le w.re; rw [hP]; nlinarith
      exact mul_le_mul_of_nonneg_left h3 hlN
    calc ‖(N:ℂ) ^ (1 - w - 1/2)‖ * ‖ε‖ * ‖DirichletCharacter.completedLFunction χ⁻¹ (1 - w)‖
        ≤ Real.exp (Real.log N * P) * ‖ε‖ * (K2 * Real.exp (4 * P)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hNp (norm_nonneg _)) hb2' (norm_nonneg _)
            (by positivity)
      _ = ‖ε‖ * K2 * Real.exp ((4 + Real.log N) * P) := by
          rw [show (4 + Real.log N) * P = Real.log N * P + 4 * P by ring, Real.exp_add]; ring
      _ ≤ max K1 ((‖ε‖ + 1) * K2) * Real.exp ((4 + Real.log N) * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          refine le_trans ?_ (le_max_right _ _)
          nlinarith [norm_nonneg ε]

lemma nt_L_real_lower {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ : ℝ) (hσ : 2 ≤ σ) :
    1 / (81 * (N:ℝ) ^ 4) ≤ ‖DirichletCharacter.LFunction χ (σ:ℂ)‖ := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hp := DirichletCharacter.norm_LFunction_product_ge_one χ (x := σ - 1) (by linarith) 0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hp
  have e1 : (1:ℂ) + ((σ - 1 : ℝ):ℂ) = (σ:ℂ) := by push_cast; ring
  rw [e1, norm_mul, norm_mul, norm_pow, norm_pow] at hp
  have hub : ∀ ψ : DirichletCharacter ℂ N, ‖DirichletCharacter.LFunction ψ (σ:ℂ)‖ ≤ 3 * N := by
    intro ψ
    have hs1 : (σ:ℂ) ≠ 1 := by exact_mod_cast (by linarith : σ ≠ 1)
    have := L_growth_raw ψ (σ:ℂ) (by simp; linarith) hs1
    have n1 : ‖(σ:ℂ) - 1‖ = σ - 1 := by
      rw [show (σ:ℂ) - 1 = ((σ - 1 : ℝ):ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
    have n2 : ‖(σ:ℂ)‖ = σ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have n3 : (σ:ℂ).re = σ := by simp
    rw [n1, n2, n3, div_self (by linarith)] at this
    have : 1 / (σ - 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  set u1 := ‖DirichletCharacter.LFunctionTrivChar N (σ:ℂ)‖ with hu1
  set ℓ := ‖DirichletCharacter.LFunction χ (σ:ℂ)‖ with hℓ
  set u2 := ‖DirichletCharacter.LFunction (χ ^ 2) (σ:ℂ)‖ with hu2
  have hu1b : u1 ≤ 3 * N := hub 1
  have hu2b : u2 ≤ 3 * N := hub (χ ^ 2)
  have hu1n : 0 ≤ u1 := norm_nonneg _
  have hu2n : 0 ≤ u2 := norm_nonneg _
  have hℓn : 0 ≤ ℓ := norm_nonneg _
  have hX : 1 ≤ 81 * (N:ℝ) ^ 4 := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    linarith
  have h4 : 1 ≤ (81 * (N:ℝ) ^ 4) * ℓ ^ 4 := by
    have hp' : 1 ≤ u1 ^ 3 * ℓ ^ 4 * u2 := hp
    have a1 : u1 ^ 3 ≤ (3 * N) ^ 3 := pow_le_pow_left₀ hu1n hu1b 3
    have a2 : u1 ^ 3 * ℓ ^ 4 * u2 ≤ (3 * N) ^ 3 * ℓ ^ 4 * (3 * N) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by positivity)) hu2b hu2n (by positivity)
    nlinarith
  by_cases hl1 : 1 ≤ ℓ
  · calc 1 / (81 * (N:ℝ) ^ 4) ≤ 1 := by rw [div_le_one (by linarith)]; exact hX
      _ ≤ ℓ := hl1
  · have hl1' : ℓ < 1 := lt_of_not_ge hl1
    have hl4 : ℓ ^ 4 ≤ ℓ := by
      have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
      rw [this]
      exact mul_le_of_le_one_right hℓn (pow_le_one₀ hℓn hl1'.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

lemma nt_gammaR_nat (k : ℕ) :
    ‖Complex.Gammaℝ (((2 * ((k:ℝ) + 1) : ℝ)) : ℂ)‖ = (Real.pi ^ (k + 1))⁻¹ * k.factorial := by
  rw [Complex.Gammaℝ_def, norm_mul]
  have hhalf : (((2 * ((k:ℝ) + 1) : ℝ)) : ℂ) / 2 = (k:ℂ) + 1 := by push_cast; ring
  rw [hhalf, Complex.Gamma_nat_eq_factorial, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have : (-(((2 * ((k:ℝ) + 1) : ℝ)) : ℂ) / 2).re = -((k:ℝ) + 1) := by
    rw [show (-(((2 * ((k:ℝ) + 1) : ℝ)) : ℂ) / 2) = ((-((k:ℝ) + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  rw [this, Real.rpow_neg Real.pi_pos.le,
    show ((k:ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]

lemma nt_gammaF_real {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ) :
    ∃ σ : ℝ, 2 ≤ σ ∧ σ ≤ 2 * m + 4 ∧
      (((m + 1).factorial : ℕ) : ℝ) ≤ Real.pi ^ (m + 2) * ‖χ.gammaFactor (σ:ℂ)‖ := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hpp : 0 < Real.pi ^ (m + 2) := pow_pos Real.pi_pos _
  have key : Real.pi ^ (m + 2) * ((Real.pi ^ (m + 1 + 1))⁻¹ * ((m + 1).factorial : ℝ)) =
      ((m + 1).factorial : ℝ) := by
    field_simp
  rcases χ.even_or_odd with he | ho
  · refine ⟨2 * (((m + 1 : ℕ) : ℝ) + 1), by push_cast; linarith, by push_cast; linarith, ?_⟩
    rw [he.gammaFactor_def, nt_gammaR_nat (m + 1), key]
  · refine ⟨2 * (m:ℝ) + 3, by linarith, by linarith, ?_⟩
    rw [ho.gammaFactor_def]
    have e : ((2 * (m:ℝ) + 3 : ℝ) : ℂ) + 1 = (((2 * (((m + 1 : ℕ) : ℝ) + 1) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [e, nt_gammaR_nat (m + 1), key]

/-- Infinitely many zeros of L(s,χ) in the critical strip, χ primitive and nontrivial. -/
theorem nt_gen_2 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) :
    Set.Infinite {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0} := by
  intro hfin
  set F := DirichletCharacter.completedLFunction χ with hFdef
  have hFd : Differentiable ℂ F := DirichletCharacter.differentiable_completedLFunction hχ
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).mp hfin.isBounded
  set r2 : ℝ := max r 1 with hr2
  have hr21 : 1 ≤ r2 := le_max_right _ _
  have hZ : ∀ w, F w = 0 → ‖w‖ ≤ r2 := by
    intro w hw
    have := hr (nt_Lam_zero_mem χ hχ hp hw)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hF0 : F 0 ≠ 0 := by
    intro h; have := (nt_Lam_zero_mem χ hχ hp h).1; simp at this
  have hF0p : 0 < ‖F 0‖ := norm_pos_iff.mpr hF0
  set R : ℝ := r2 + 1 with hR
  obtain ⟨K3, hK3⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn
    hFd.continuous.continuousOn
  have hb : ∀ w ∈ Metric.closedBall (0:ℂ) R,
      ‖F w‖ ≤ Real.exp (Real.log (max K3 1 / ‖F 0‖)) * ‖F 0‖ := by
    intro w hw
    rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hF0p.ne']
    exact (hK3 w hw).trans (le_max_left _ _)
  obtain ⟨zs, h, hz, hd, hne, hfac, -⟩ := factor_jensen (f := F) (s0 := 0) (r2 := r2) (R := R)
    (by linarith) (by linarith) hFd hF0 hb
  have hz' : ∀ ρ ∈ zs, ‖ρ‖ ≤ r2 := fun ρ hρ => by simpa using hz ρ hρ
  have hne' : ∀ w, h w ≠ 0 := by
    intro w hw0
    by_cases hw : ‖w‖ ≤ r2
    · exact hne w (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw) hw0
    · exact hw (hZ w (by rw [hfac, hw0, mul_zero]))
  obtain ⟨K, B, hK, hB, hFb⟩ := nt_Lam_bound_all χ hχ hp
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0:ℂ) (r2 + 1)).exists_bound_of_continuousOn
    hd.continuous.continuousOn
  set K' : ℝ := max K2 K with hK'
  have hK'K : K ≤ K' := le_max_right _ _
  have hhb : ∀ w, ‖h w‖ ≤ K' * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := by
    intro w
    have hw0 := norm_nonneg w
    have hl : 0 ≤ Real.log (‖w‖ + 5) := Real.log_nonneg (by linarith)
    have hE : 1 ≤ Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) :=
      Real.one_le_exp (by positivity)
    by_cases hw : ‖w‖ ≤ r2 + 1
    · have h1 := hK2 w (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw)
      have h2 : K2 ≤ K' := le_max_left _ _
      nlinarith
    · push_neg at hw
      have hp1 : (1:ℝ) ^ zs.length ≤ ‖zprod zs w‖ := zprod_norm_ge_pow zs w 1 (by norm_num)
        (fun ρ hρ => by have := norm_sub_norm_le w ρ; have := hz' ρ hρ; linarith)
      rw [one_pow] at hp1
      have hx : ‖F w‖ ≤ K * Real.exp (B * ((‖w‖ + 5) * Real.log (‖w‖ + 5))) := hFb w
      rw [hfac, norm_mul] at hx
      have hh0 := norm_nonneg (h w)
      nlinarith
  obtain ⟨a, ha⟩ := nt_exp_linear hd hne' (by linarith : (0:ℝ) < K') hB hhb
  have hH0 : 0 < ‖h 0‖ := norm_pos_iff.mpr (hne' 0)
  have hup : ∀ m : ℕ, ((m.factorial : ℕ) : ℝ) ≤
      (81 * (N:ℝ) ^ 4 * Real.pi ^ 2 * ‖h 0‖ *
        Real.exp (zs.length * (4 + r2) + 4 * ‖a‖)) *
        (Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖)) ^ m := by
    intro m
    obtain ⟨σ, hσ2, hσm, hg⟩ := nt_gammaF_real χ m
    have hσ0 : 0 ≤ σ := by linarith
    have hL := nt_L_real_lower χ σ hσ2
    have hFσ : F (σ:ℂ) = χ.gammaFactor (σ:ℂ) * DirichletCharacter.LFunction χ (σ:ℂ) :=
      nt_Lam_eq χ (σ:ℂ) (by simp; linarith)
    have hfm : ((m.factorial : ℕ) : ℝ) ≤ (((m + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hX : 0 < 81 * (N:ℝ) ^ 4 := by positivity
    have hlow : ((m.factorial : ℕ) : ℝ) ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) * ‖F (σ:ℂ)‖ := by
      rw [hFσ, norm_mul]
      have hgn := norm_nonneg (χ.gammaFactor (σ:ℂ))
      have : 1 ≤ 81 * (N:ℝ) ^ 4 * ‖DirichletCharacter.LFunction χ (σ:ℂ)‖ := by
        rw [div_le_iff₀ hX] at hL; linarith
      have hpp : 0 < Real.pi ^ (m + 2) := pow_pos Real.pi_pos _
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hpp.le hgn)]
    rw [hfac, norm_mul, ha, norm_mul, Complex.norm_exp] at hlow
    have hzp : ‖zprod zs (σ:ℂ)‖ ≤ (σ + r2) ^ zs.length :=
      zprod_norm_le_pow zs _ _ (by linarith) (fun ρ hρ => by
        have := norm_sub_le (σ:ℂ) ρ
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0] at this
        linarith [hz' ρ hρ])
    have hre : (a * (σ:ℂ)).re ≤ ‖a‖ * σ := by
      have := Complex.re_le_norm (a * (σ:ℂ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0] at this
      exact this
    have hpw : (σ + r2) ^ zs.length ≤ Real.exp (zs.length * (σ + r2)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (σ + r2)]) _
    have hE : Real.exp (zs.length * (σ + r2)) * Real.exp (‖a‖ * σ) ≤
        Real.exp (zs.length * (4 + r2) + 4 * ‖a‖) * Real.exp (2 * zs.length + 2 * ‖a‖) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hn0 : (0:ℝ) ≤ zs.length := Nat.cast_nonneg _
      have ha0 := norm_nonneg a
      nlinarith
    have hA0 : 0 ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) := by positivity
    calc ((m.factorial : ℕ) : ℝ)
        ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) *
            (‖zprod zs (σ:ℂ)‖ * (‖h 0‖ * Real.exp (a * (σ:ℂ)).re)) := hlow
      _ ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) *
            ((σ + r2) ^ zs.length * (‖h 0‖ * Real.exp (‖a‖ * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hzp (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr hre) hH0.le) (by positivity) (by positivity)) hA0
      _ ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) *
            (Real.exp (zs.length * (σ + r2)) * (‖h 0‖ * Real.exp (‖a‖ * σ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpw (by positivity)) hA0
      _ = 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) * ‖h 0‖ *
            (Real.exp (zs.length * (σ + r2)) * Real.exp (‖a‖ * σ)) := by ring
      _ ≤ 81 * (N:ℝ) ^ 4 * Real.pi ^ (m + 2) * ‖h 0‖ *
            (Real.exp (zs.length * (4 + r2) + 4 * ‖a‖) * Real.exp (2 * zs.length + 2 * ‖a‖) ^ m) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (81 * (N:ℝ) ^ 4 * Real.pi ^ 2 * ‖h 0‖ *
            Real.exp (zs.length * (4 + r2) + 4 * ‖a‖)) *
            (Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖)) ^ m := by ring
  set A : ℝ := 81 * (N:ℝ) ^ 4 * Real.pi ^ 2 * ‖h 0‖ *
    Real.exp (zs.length * (4 + r2) + 4 * ‖a‖) with hA
  set Q : ℝ := Real.pi * Real.exp (2 * zs.length + 2 * ‖a‖) with hQ
  have hA0 : 0 < A := by rw [hA]; positivity
  have hT := FloorSemiring.tendsto_pow_div_factorial_atTop Q
  obtain ⟨m, hm⟩ := (hT.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1 / A))).exists
  have hm' : Q ^ m / ((m.factorial : ℕ) : ℝ) < 1 / A := hm
  have hf : (0:ℝ) < ((m.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [div_lt_div_iff₀ hf hA0] at hm'
  have := hup m
  nlinarith

end NTL2



section NTC
open Complex

lemma disk_bound_generic {f : ℂ → ℂ} {K K' : ℝ} (hK : 1 ≤ K) (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((3/2:ℂ) + (γ:ℂ) * Complex.I) (6/5),
      ‖f w‖ ≤ Real.exp (Real.log (10 * K * K' * |γ| ^ 2)) *
        ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  intro w hw
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hγ0 : 0 < |γ| := by linarith
  have hγne : |γ| ≠ 0 := hγ0.ne'
  have hK'0 : K' ≠ 0 := by linarith
  have hlow0 := hlow γ hγ
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 3/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 4/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 3 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 3/2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
    linarith
  have hwm1 : 4/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hfw := hgr w (by linarith) hw1
  have a : 1 / ‖w - 1‖ ≤ 5/4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have b : ‖w‖ / w.re ≤ 10/3 * (|γ| + 3) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith
  have hfw2 : ‖f w‖ ≤ K * (10 * |γ|) := by
    refine hfw.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)); linarith
  have e : K * (10 * |γ|) = 10 * K * K' * |γ| ^ 2 * (1 / (K' * |γ|)) := by
    field_simp
  calc ‖f w‖ ≤ K * (10 * |γ|) := hfw2
    _ = 10 * K * K' * |γ| ^ 2 * (1 / (K' * |γ|)) := e
    _ ≤ 10 * K * K' * |γ| ^ 2 * ‖f s0‖ := mul_le_mul_of_nonneg_left hlow0 (by positivity)

lemma window_count_generic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) (γ : ℝ) (hγ : 2 ≤ |γ|) (S : Set ℂ)
    (hS : ∀ w ∈ S, ‖w - ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ ≤ 28/25 ∧ f w = 0) :
    S.Finite ∧ (S.ncard : ℝ) * Real.log (15/14) ≤ Real.log (10 * K * K' * |γ| ^ 2) := by
  have hs0 : f ((3/2:ℂ) + (γ:ℂ) * Complex.I) ≠ 0 := hnz _ (by simp; norm_num)
  obtain ⟨zs, h, hz, hd, hne, hfac, hlen⟩ := factor_jensen (f := f)
    (s0 := (3/2:ℂ) + (γ:ℂ) * Complex.I) (r2 := 28/25) (R := 6/5) (by norm_num) (by norm_num)
    hf hs0 (disk_bound_generic hK hK' hgr hlow γ hγ)
  have hsub : S ⊆ (zs.toFinset : Set ℂ) := by
    intro w hw
    obtain ⟨h1, h0⟩ := hS w hw
    rw [hfac] at h0
    rw [List.coe_toFinset, Set.mem_setOf_eq]
    rcases mul_eq_zero.mp h0 with h4 | h4
    · exact zprod_zero_mem _ _ h4
    · exact absurd h4 (hne w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1))
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hc : S.ncard ≤ zs.length :=
    calc S.ncard ≤ (zs.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = zs.toFinset.card := Set.ncard_coe_finset _
      _ ≤ zs.length := List.toFinset_card_le zs
  have hq : (6/5:ℝ) / (28/25) = 15/14 := by norm_num
  rw [hq] at hlen
  have hl := Real.log_le_log (by positivity) hlen
  rw [Real.log_pow, Real.log_exp] at hl
  have hlq : 0 ≤ Real.log (15/14:ℝ) := Real.log_nonneg (by norm_num)
  have : (S.ncard : ℝ) ≤ zs.length := by exact_mod_cast hc
  nlinarith

lemma head_finite_generic {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) :
    {s : ℂ | 1/2 ≤ s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ 2 ∧ f s = 0}.Finite := by
  set s0 : ℂ := (3/2:ℂ) + Complex.I with hs0
  have hf0 : f s0 ≠ 0 := hnz s0 (by simp [hs0]; norm_num)
  have hfp : 0 < ‖f s0‖ := norm_pos_iff.mpr hf0
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall s0 (29/20)).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  set M : ℝ := Real.log (max K2 1 / ‖f s0‖) with hM
  have hb : ∀ w ∈ Metric.closedBall s0 (29/20), ‖f w‖ ≤ Real.exp M * ‖f s0‖ := by
    intro w hw
    rw [hM, Real.exp_log (by positivity), div_mul_cancel₀ _ hfp.ne']
    exact (hK2 w hw).trans (le_max_left _ _)
  obtain ⟨zs, h, hz, hd, hne, hfac, -⟩ := factor_jensen (f := f) (s0 := s0) (r2 := 71/50)
    (R := 29/20) (by norm_num) (by norm_num) hf hf0 hb
  refine (Finset.finite_toSet zs.toFinset).subset ?_
  rintro w ⟨h1, h2, h3, h4, h0⟩
  have hwin : ‖w - s0‖ ≤ 71/50 := by
    have hre : (w - s0).re = w.re - 3/2 := by simp [hs0]
    have him : (w - s0).im = w.im - 1 := by simp [hs0]
    have hsq := Complex.sq_norm (w - s0)
    rw [Complex.normSq_apply, hre, him] at hsq
    nlinarith [norm_nonneg (w - s0)]
  rw [hfac] at h0
  rw [List.coe_toFinset, Set.mem_setOf_eq]
  rcases mul_eq_zero.mp h0 with h5 | h5
  · exact zprod_zero_mem _ _ h5
  · exact absurd h5 (hne w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hwin))

def zsetH (f : ℂ → ℂ) (T : ℝ) : Set ℂ :=
  {s : ℂ | 1/2 ≤ s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ f s = 0}

def winH (f : ℂ → ℂ) (n : ℕ) : Set ℂ :=
  {s : ℂ | 1/2 ≤ s.re ∧ s.re < 1 ∧ (n:ℝ) < s.im ∧ s.im ≤ (n:ℝ) + 1 ∧ f s = 0}

lemma winH_in_disk (f : ℂ → ℂ) (n : ℕ) :
    ∀ w ∈ winH f n, ‖w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ):ℂ) * Complex.I)‖ ≤ 28/25 ∧ f w = 0 := by
  rintro w ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, h5⟩
  have hre : (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ):ℂ) * Complex.I)).re = w.re - 3/2 := by simp
  have him : (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ):ℂ) * Complex.I)).im = w.im - ((n:ℝ) + 1/2) := by
    simp
  have hsq := Complex.sq_norm (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ):ℂ) * Complex.I))
  rw [Complex.normSq_apply, hre, him] at hsq
  nlinarith [norm_nonneg (w - ((3/2:ℂ) + (((n:ℝ) + 1/2 : ℝ):ℂ) * Complex.I)),
    mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ 5/2 - w.re),
    mul_nonneg (by linarith : (0:ℝ) ≤ w.im - n) (by linarith : (0:ℝ) ≤ (n:ℝ) + 1 - w.im)]

/-- generic: Jensen windows give the T log T count for any f with the generic hypotheses. -/
theorem count_generic {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K K' : ℝ} (hK : 1 ≤ K)
    (hK' : 1 ≤ K')
    (hgr : ∀ w : ℂ, 0 < w.re → w ≠ 1 → ‖f w‖ ≤ K * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re))
    (hlow : ∀ γ : ℝ, 2 ≤ |γ| → 1 / (K' * |γ|) ≤ ‖f ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖)
    (hnz : ∀ w : ℂ, 1 ≤ w.re → f w ≠ 0) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ((zsetH f T).ncard : ℝ) ≤ C * T * Real.log T := by
  set A0 : ℝ := 10 * K * K' with hA0
  have hA1 : 1 ≤ A0 := by rw [hA0]; nlinarith
  have hlA : 0 ≤ Real.log A0 := Real.log_nonneg hA1
  have hL : 0 < Real.log (15/14:ℝ) := Real.log_pos (by norm_num)
  -- windows
  have hW : ∀ n : ℕ, 2 ≤ n → (winH f n).Finite ∧
      ((winH f n).ncard : ℝ) ≤ (2 * Real.log A0 + 4) / Real.log (15/14) * Real.log n := by
    intro n hn
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hγ : |(n:ℝ) + 1/2| = (n:ℝ) + 1/2 := abs_of_pos (by positivity)
    obtain ⟨hfin, hc⟩ := window_count_generic hf hK hK' hgr hlow hnz ((n:ℝ) + 1/2)
      (by rw [hγ]; linarith) (winH f n) (winH_in_disk f n)
    refine ⟨hfin, ?_⟩
    rw [hγ] at hc
    have hln : 1/2 ≤ Real.log n := by
      have := Real.log_le_log (by norm_num) hn2
      have := Real.log_two_gt_d9; linarith
    have hlg : Real.log ((n:ℝ) + 1/2) ≤ 2 * Real.log n := by
      have : Real.log ((n:ℝ) + 1/2) ≤ Real.log ((n:ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hM : Real.log (10 * K * K' * ((n:ℝ) + 1/2) ^ 2) ≤ (2 * Real.log A0 + 4) * Real.log n := by
      rw [show 10 * K * K' = A0 by rw [hA0], Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      nlinarith [mul_nonneg hlA (by linarith : (0:ℝ) ≤ Real.log n - 1/2)]
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]; nlinarith
  -- finiteness
  have hsplit : ∀ n : ℕ, zsetH f ((n:ℝ) + 1) ⊆ zsetH f n ∪ winH f n := by
    intro n s ⟨h1, h2, h3, h4, h5⟩
    by_cases him : s.im ≤ n
    · exact Or.inl ⟨h1, h2, h3, him, h5⟩
    · exact Or.inr ⟨h1, h2, lt_of_not_ge him, h4, h5⟩
  have hfin2 : ∀ k : ℕ, (zsetH f ((k:ℝ) + 2)).Finite := by
    intro k
    induction k with
    | zero =>
      refine (head_finite_generic hf hnz).subset ?_
      rintro s ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, by simpa using h4, h5⟩
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) + 2 = (((k + 2 : ℕ)) : ℝ) + 1 := by push_cast; ring
      rw [e]
      refine ((show (zsetH f (((k + 2 : ℕ)) : ℝ)).Finite by
        have : ((k + 2 : ℕ) : ℝ) = (k:ℝ) + 2 := by push_cast; ring
        rw [this]; exact ih).union (hW (k + 2) (by omega)).1).subset (hsplit (k + 2))
  have hfin : ∀ T : ℝ, (zsetH f T).Finite := by
    intro T
    refine (hfin2 ⌈T⌉₊).subset ?_
    rintro s ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, by linarith [Nat.le_ceil T], h5⟩
  have hmono : ∀ T₁ T₂ : ℝ, T₁ ≤ T₂ → (zsetH f T₁).ncard ≤ (zsetH f T₂).ncard := by
    intro T₁ T₂ h
    apply Set.ncard_le_ncard _ (hfin T₂)
    rintro s ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.trans h, h5⟩
  set C : ℝ := (2 * Real.log A0 + 4) / Real.log (15/14) with hCdef
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  have hwin' : ∀ n : ℕ, 2 ≤ n →
      ((zsetH f ((n:ℝ) + 1)).ncard : ℝ) ≤ (zsetH f n).ncard + C * Real.log n := by
    intro n hn
    have h1 : (zsetH f ((n:ℝ) + 1)).ncard ≤ (zsetH f n).ncard + (winH f n).ncard :=
      (Set.ncard_le_ncard (hsplit n) ((hfin _).union (hW n hn).1)).trans (Set.ncard_union_le _ _)
    have h1' : ((zsetH f ((n:ℝ) + 1)).ncard : ℝ) ≤ (zsetH f n).ncard + (winH f n).ncard := by
      exact_mod_cast h1
    linarith [(hW n hn).2]
  have hind : ∀ k : ℕ, ((zsetH f ((k+2 : ℕ):ℝ)).ncard : ℝ) ≤
      (zsetH f 2).ncard + C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) := by
    intro k
    induction k with
    | zero =>
      have : 0 ≤ C * ((0+2:ℕ):ℝ) * Real.log ((0+2:ℕ):ℝ) := by
        apply mul_nonneg (mul_nonneg hC (by positivity)); apply Real.log_nonneg; norm_num
      norm_num at this ⊢; linarith
    | succ k ih =>
      have h1 := hwin' (k+2) (by omega)
      have e : (((k+1+2 : ℕ)) : ℝ) = ((k+2 : ℕ):ℝ) + 1 := by push_cast; ring
      rw [e]
      have hlk : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (((k+2:ℕ):ℝ)+1) :=
        Real.log_le_log (by positivity) (by linarith)
      have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
      have : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) + C * Real.log ((k+2:ℕ):ℝ)
          ≤ C * (((k+2:ℕ):ℝ)+1) * Real.log (((k+2:ℕ):ℝ)+1) := by
        have hp : (0:ℝ) ≤ ((k+2:ℕ):ℝ) + 1 := by positivity
        have := mul_le_mul_of_nonneg_left hlk (mul_nonneg hC hp)
        nlinarith
      linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨((zsetH f 2).ncard : ℝ) / Real.log 2 + 4 * C, fun T hT => ?_⟩
  have hTlog : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlT : 0 < Real.log T := lt_of_lt_of_le hl2 hTlog
  have hn2 : 2 ≤ ⌈T⌉₊ := by
    have : (2:ℝ) ≤ ⌈T⌉₊ := le_trans hT (Nat.le_ceil T)
    exact_mod_cast this
  obtain ⟨k, hk⟩ : ∃ k, ⌈T⌉₊ = k + 2 := ⟨⌈T⌉₊ - 2, by omega⟩
  have hTn : T ≤ ((k+2:ℕ):ℝ) := by rw [← hk]; exact Nat.le_ceil T
  have hnT : ((k+2:ℕ):ℝ) < T + 1 := by rw [← hk]; exact Nat.ceil_lt_add_one (by linarith)
  have h1 := hmono _ _ hTn
  have h2 := hind k
  have hn2T : ((k+2:ℕ):ℝ) ≤ 2 * T := by linarith
  have hlogn : Real.log ((k+2:ℕ):ℝ) ≤ 2 * Real.log T := by
    have : Real.log ((k+2:ℕ):ℝ) ≤ Real.log (2 * T) :=
      Real.log_le_log (by positivity) hn2T
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hl0 : 0 ≤ Real.log ((k+2:ℕ):ℝ) := Real.log_nonneg (by push_cast; linarith)
  have hA : C * ((k+2:ℕ):ℝ) * Real.log ((k+2:ℕ):ℝ) ≤ 4 * C * T * Real.log T := by
    have := mul_le_mul hn2T hlogn hl0 (by linarith)
    nlinarith
  have hB : ((zsetH f 2).ncard : ℝ) ≤ ((zsetH f 2).ncard : ℝ) / Real.log 2 * T * Real.log T := by
    have hN : (0:ℝ) ≤ (zsetH f 2).ncard := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hl2]
    have : Real.log 2 ≤ T * Real.log T := by nlinarith
    nlinarith
  have h1' : ((zsetH f T).ncard : ℝ) ≤ (zsetH f ((k+2:ℕ):ℝ)).ncard := by exact_mod_cast h1
  nlinarith

/-- Zero count for Dirichlet L-functions (χ ≠ 1): zeros with 1/2 ≤ Re < 1, 0 < Im ≤ T
  number ≤ C T log T. -/
theorem nt_gen_3 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ((zsetH (DirichletCharacter.LFunction χ) T).ncard : ℝ) ≤ C * T * Real.log T := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hK' : (1:ℝ) ≤ 192 * (N:ℝ) ^ 4 := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    linarith
  exact count_generic (DirichletCharacter.differentiable_LFunction hχ) hN hK'
    (fun w h0 h1 => L_growth_raw χ w h0 h1) (fun γ hγ => L_lower χ γ hγ)
    (fun w hw => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hw)

end NTC


section NTU
open Complex

/-- lower bound at 3/2 + iγ for EVERY real γ. -/
lemma L_lower_all {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) :
    1 / ((256 * (N:ℝ) ^ 4) * (|γ| + 1)) ≤
      ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hγ0 := abs_nonneg γ
  have hp := DirichletCharacter.norm_LFunction_product_ge_one χ (x := 1/2) (by norm_num) γ
  have e1 : (1:ℂ) + ((1/2:ℝ):ℂ) = (3/2:ℂ) := by push_cast; norm_num
  have e2 : (3/2:ℂ) + Complex.I * (γ:ℂ) = (3/2:ℂ) + (γ:ℂ) * Complex.I := by ring
  have e3 : (3/2:ℂ) + 2 * Complex.I * (γ:ℂ) =
      (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [e1, e2, e3, norm_mul, norm_mul, norm_pow, norm_pow] at hp
  set u1 := ‖DirichletCharacter.LFunctionTrivChar N (3/2:ℂ)‖ with hu1
  set ℓ := ‖DirichletCharacter.LFunction χ ((3/2:ℂ) + (γ:ℂ) * Complex.I)‖ with hℓ
  set u2 := ‖DirichletCharacter.LFunction (χ ^ 2) ((3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I)‖
    with hu2
  have hu1b : u1 ≤ 4 * N := by
    have := L_growth_raw (1 : DirichletCharacter ℂ N) (3/2:ℂ) (by norm_num) (by norm_num)
    have n1 : ‖(3/2:ℂ) - 1‖ = 1/2 := by
      rw [show (3/2:ℂ) - 1 = ((1/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n2 : ‖(3/2:ℂ)‖ = 3/2 := by
      rw [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by push_cast; norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have n3 : (3/2:ℂ).re = 3/2 := by norm_num
    rw [n1, n2, n3] at this
    rw [hu1]; linarith
  have hu2b : u2 ≤ 4 * N * (|γ| + 1) := by
    set w : ℂ := (3/2:ℂ) + (((2 * γ : ℝ)) : ℂ) * Complex.I with hw
    have hwre : w.re = 3/2 := by simp [hw]
    have hw1 : w ≠ 1 := by
      intro h; have := congrArg Complex.re h; rw [hwre] at this; norm_num at this
    have := L_growth_raw (χ ^ 2) w (by rw [hwre]; norm_num) hw1
    have hwm1 : 1/2 ≤ ‖w - 1‖ := by
      have h1 := Complex.abs_re_le_norm (w - 1)
      have hre : (w - 1).re = 1/2 := by rw [Complex.sub_re, hwre]; norm_num
      rw [hre] at h1; norm_num at h1; linarith
    have hnw : ‖w‖ ≤ 3/2 + 2 * |γ| := by
      rw [hw]; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      norm_num
    have a : 1 / ‖w - 1‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 1 + 4/3 * |γ| := by
      rw [hwre, div_le_iff₀ (by norm_num)]; linarith
    have hNn : (0:ℝ) ≤ N := by linarith
    rw [hu2]
    calc ‖DirichletCharacter.LFunction (χ ^ 2) w‖ ≤ N * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re) := this
      _ ≤ N * (1 + 2 + (1 + 4/3 * |γ|)) := by
          apply mul_le_mul_of_nonneg_left _ hNn; linarith
      _ ≤ 4 * N * (|γ| + 1) := by nlinarith
  have hu1n : 0 ≤ u1 := norm_nonneg _
  have hu2n : 0 ≤ u2 := norm_nonneg _
  have hℓn : 0 ≤ ℓ := norm_nonneg _
  have hX : 1 ≤ (256 * (N:ℝ) ^ 4) * (|γ| + 1) := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 4 := one_le_pow₀ hN
    nlinarith
  have h4 : 1 ≤ ((256 * (N:ℝ) ^ 4) * (|γ| + 1)) * ℓ ^ 4 := by
    have hp' : 1 ≤ u1 ^ 3 * ℓ ^ 4 * u2 := hp
    have a1 : u1 ^ 3 ≤ (4 * N) ^ 3 := pow_le_pow_left₀ hu1n hu1b 3
    have a2 : u1 ^ 3 * ℓ ^ 4 * u2 ≤ (4 * N) ^ 3 * ℓ ^ 4 * (4 * N * (|γ| + 1)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right a1 (by positivity)) hu2b hu2n (by positivity)
    nlinarith
  by_cases hl1 : 1 ≤ ℓ
  · calc 1 / ((256 * (N:ℝ) ^ 4) * (|γ| + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; exact hX
      _ ≤ ℓ := hl1
  · have hl1' : ℓ < 1 := lt_of_not_ge hl1
    have hl4 : ℓ ^ 4 ≤ ℓ := by
      have : ℓ ^ 4 = ℓ * ℓ ^ 3 := by ring
      rw [this]
      exact mul_le_of_le_one_right hℓn (pow_le_one₀ hℓn hl1'.le)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- uniform window count: zeros of L(s,χ) with 1/2 ≤ Re < 1, n < Im ≤ n+1. -/
lemma unif_window {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    (winH (DirichletCharacter.LFunction χ) n).Finite ∧
    ((winH (DirichletCharacter.LFunction χ) n).ncard : ℝ) * Real.log (15/14) ≤
      Real.log (2560 * (N:ℝ) ^ 5 * ((n:ℝ) + 4) ^ 3) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set L := DirichletCharacter.LFunction χ with hLdef
  set F : ℂ → ℂ := fun s => (s - 1) * L s with hF
  have hFd : Differentiable ℂ F :=
    (differentiable_id.sub (differentiable_const 1)).mul (DirichletCharacter.differentiable_LFunction hχ)
  set γ : ℝ := (n:ℝ) + 1/2 with hγ
  have hγ0 : 0 < γ := by positivity
  set s0 : ℂ := (3/2:ℂ) + (γ:ℂ) * Complex.I with hs0
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp [hs0] at this; norm_num at this
  have hLs0 : L s0 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [hs0]; norm_num)
  have hFs0 : F s0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hs01) hLs0
  have hlow := L_lower_all χ γ
  rw [abs_of_pos hγ0] at hlow
  have hn1 : 1/2 ≤ ‖s0 - 1‖ := by
    have h1 := Complex.abs_re_le_norm (s0 - 1)
    have hre : (s0 - 1).re = 1/2 := by simp [hs0]; norm_num
    rw [hre] at h1; norm_num at h1; linarith
  have hn1' : ‖s0 - 1‖ ≤ 1/2 + γ := by
    rw [show s0 - 1 = (1/2:ℂ) + (γ:ℂ) * Complex.I by rw [hs0]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ0]
    norm_num
  set c : ℝ := 2560 * (N:ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 5 := one_le_pow₀ hN
    rw [hc]; linarith
  have hb : ∀ w ∈ Metric.closedBall s0 (6/5),
      ‖F w‖ ≤ Real.exp (Real.log (c * (γ + 3) ^ 3)) * ‖F s0‖ := by
    intro w hw
    rw [Real.exp_log (by positivity)]
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hFs0n : ‖F s0‖ = ‖s0 - 1‖ * ‖L s0‖ := by simp only [hF]; rw [norm_mul]
    have hlo : 1 / (512 * (N:ℝ) ^ 4 * (γ + 1)) ≤ ‖F s0‖ := by
      rw [hFs0n]
      have hp : 0 < 256 * (N:ℝ) ^ 4 * (γ + 1) := by positivity
      calc 1 / (512 * (N:ℝ) ^ 4 * (γ + 1)) = (1/2) * (1 / ((256 * (N:ℝ) ^ 4) * (γ + 1))) := by
            field_simp; ring
        _ ≤ ‖s0 - 1‖ * ‖L s0‖ := mul_le_mul hn1 hlow (by positivity) (norm_nonneg _)
    have hre := Complex.abs_re_le_norm (w - s0)
    have hre' : (w - s0).re = w.re - 3/2 := by simp [hs0]
    rw [hre'] at hre
    have hwre1 : 3/10 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
    have hnw : ‖w‖ ≤ γ + 3 := by
      have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
        have := norm_add_le s0 (w - s0); simpa using this
      have h2 : ‖s0‖ ≤ 3/2 + γ := by
        rw [hs0]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ0]
        norm_num
      linarith
    have hwm : ‖w - 1‖ ≤ γ + 2 := by
      have h1 : ‖w - 1‖ ≤ ‖w - s0‖ + ‖s0 - 1‖ := by
        have := norm_add_le (w - s0) (s0 - 1); simpa using this
      linarith
    have hFw : ‖F w‖ ≤ 5 * N * (γ + 3) ^ 2 := by
      by_cases hw1 : w = 1
      · rw [hw1]; simp [hF]; positivity
      have hw1n : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw1)
      have hg := L_growth_raw χ w (by linarith) hw1
      simp only [hF]; rw [norm_mul]
      have b : ‖w‖ / w.re ≤ 10/3 * (γ + 3) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ ‖w‖ := norm_nonneg _
        nlinarith
      have e : ‖w - 1‖ * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re) = ‖w - 1‖ + 1 + ‖w - 1‖ * (‖w‖ / w.re) := by
        field_simp
      calc ‖w - 1‖ * ‖L w‖ ≤ ‖w - 1‖ * (N * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re)) :=
            mul_le_mul_of_nonneg_left hg hw1n.le
        _ = N * (‖w - 1‖ * (1 + 1 / ‖w - 1‖ + ‖w‖ / w.re)) := by ring
        _ = N * (‖w - 1‖ + 1 + ‖w - 1‖ * (‖w‖ / w.re)) := by rw [e]
        _ ≤ N * ((γ + 2) + 1 + (γ + 2) * (10/3 * (γ + 3))) := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            have := mul_le_mul hwm b (div_nonneg (norm_nonneg _) (by linarith)) (by linarith)
            linarith
        _ ≤ 5 * N * (γ + 3) ^ 2 := by nlinarith
    calc ‖F w‖ ≤ 5 * N * (γ + 3) ^ 2 := hFw
      _ = c * (γ + 3) ^ 3 * (1 / (512 * (N:ℝ) ^ 4 * (γ + 1))) *
            ((γ + 1) / (γ + 3)) := by rw [hc]; field_simp; ring
      _ ≤ c * (γ + 3) ^ 3 * (1 / (512 * (N:ℝ) ^ 4 * (γ + 1))) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ ≤ c * (γ + 3) ^ 3 * ‖F s0‖ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hlo (by positivity)
  obtain ⟨zs, h, hz, hd, hne, hfac, hlen⟩ := factor_jensen (f := F) (s0 := s0) (r2 := 28/25)
    (R := 6/5) (by norm_num) (by norm_num) hFd hFs0 hb
  have hsub : winH L n ⊆ (zs.toFinset : Set ℂ) := by
    intro w hw
    obtain ⟨h1, h0⟩ := winH_in_disk L n w hw
    have hF0 : F w = 0 := by simp only [hF]; rw [h0, mul_zero]
    rw [hfac] at hF0
    rw [List.coe_toFinset, Set.mem_setOf_eq]
    rcases mul_eq_zero.mp hF0 with h4 | h4
    · exact zprod_zero_mem _ _ h4
    · exact absurd h4 (hne w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1))
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  have hcnt : (winH L n).ncard ≤ zs.length :=
    calc (winH L n).ncard ≤ (zs.toFinset : Set ℂ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = zs.toFinset.card := Set.ncard_coe_finset _
      _ ≤ zs.length := List.toFinset_card_le zs
  have hq : (6/5:ℝ) / (28/25) = 15/14 := by norm_num
  rw [hq] at hlen
  have hl := Real.log_le_log (by positivity) hlen
  rw [Real.log_pow, Real.log_exp] at hl
  have hlq : 0 ≤ Real.log (15/14:ℝ) := Real.log_nonneg (by norm_num)
  have h3 : ((winH L n).ncard : ℝ) ≤ zs.length := by exact_mod_cast hcnt
  have hmono : Real.log (c * (γ + 3) ^ 3) ≤ Real.log (c * ((n:ℝ) + 4) ^ 3) :=
    Real.log_le_log (by positivity) (by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact pow_le_pow_left₀ (by positivity) (by rw [hγ]; linarith) 3)
  nlinarith

/-- UNIFORM zero count: for every N and every χ ≠ 1 mod N, the zeros with 1/2 ≤ Re < 1,
  0 < Im ≤ T number at most 700 T log(N T). -/
theorem nt_gen_3_unif {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∀ T : ℝ, 2 ≤ T →
      ((zsetH (DirichletCharacter.LFunction χ) T).ncard : ℝ) ≤ 700 * T * Real.log (N * T) := by
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set L := DirichletCharacter.LFunction χ with hLdef
  set c : ℝ := 2560 * (N:ℝ) ^ 5 with hc
  have hc1 : 1 ≤ c := by
    have : (1:ℝ) ≤ (N:ℝ) ^ 5 := one_le_pow₀ hN
    rw [hc]; linarith
  have hL15 : 0 < Real.log (15/14:ℝ) := Real.log_pos (by norm_num)
  -- induction over integer heights
  have hsplit : ∀ n : ℕ, zsetH L ((n:ℝ) + 1) ⊆ zsetH L n ∪ winH L n := by
    intro n s ⟨h1, h2, h3, h4, h5⟩
    by_cases him : s.im ≤ n
    · exact Or.inl ⟨h1, h2, h3, him, h5⟩
    · exact Or.inr ⟨h1, h2, lt_of_not_ge him, h4, h5⟩
  have hind : ∀ k : ℕ, (zsetH L k).Finite ∧
      ((zsetH L k).ncard : ℝ) * Real.log (15/14) ≤ k * Real.log (c * ((k:ℝ) + 4) ^ 3) := by
    intro k
    induction k with
    | zero =>
      have : zsetH L ((0:ℕ):ℝ) = ∅ := by
        ext s; simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, h3, h4, _⟩; push_cast at h4; linarith
      rw [this]; simp
    | succ k ih =>
      obtain ⟨hf, hb⟩ := ih
      obtain ⟨hwf, hwb⟩ := unif_window χ hχ k
      have e : (((k + 1 : ℕ)) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
      have hs := hsplit k
      rw [← e] at hs
      refine ⟨(hf.union hwf).subset hs, ?_⟩
      have h1 : (zsetH L ((k+1:ℕ):ℝ)).ncard ≤ (zsetH L k).ncard + (winH L k).ncard :=
        (Set.ncard_le_ncard hs (hf.union hwf)).trans (Set.ncard_union_le _ _)
      have h1' : ((zsetH L ((k+1:ℕ):ℝ)).ncard : ℝ) ≤ (zsetH L k).ncard + (winH L k).ncard := by
        exact_mod_cast h1
      have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hm : Real.log (c * ((k:ℝ) + 4) ^ 3) ≤ Real.log (c * (((k+1:ℕ):ℝ) + 4) ^ 3) :=
        Real.log_le_log (by positivity) (by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3)
      have hl0 : 0 ≤ Real.log (c * ((k:ℝ) + 4) ^ 3) := Real.log_nonneg (by
        have : (1:ℝ) ≤ ((k:ℝ) + 4) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith)
      rw [e] at hm ⊢
      have := mul_le_mul_of_nonneg_right h1' hL15.le
      nlinarith
  intro T hT
  have hk := hind ⌈T⌉₊
  have hsub : zsetH L T ⊆ zsetH L (⌈T⌉₊ : ℝ) := by
    rintro s ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.trans (Nat.le_ceil T), h5⟩
  have h1 : ((zsetH L T).ncard : ℝ) ≤ (zsetH L (⌈T⌉₊ : ℝ)).ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hk.1
  have hkT : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ T); linarith
  have hk2 : (2:ℝ) ≤ ⌈T⌉₊ := le_trans hT (Nat.le_ceil T)
  -- log bound
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hNT : Real.log (N * T) = Real.log N + Real.log T :=
    Real.log_mul (by positivity) (by positivity)
  have hl2 : (0.69:ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlT2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hkey : Real.log (c * ((⌈T⌉₊ : ℝ) + 4) ^ 3) ≤ 23 * Real.log (N * T) := by
    have hk4 : (⌈T⌉₊ : ℝ) + 4 ≤ 4 * T := by linarith
    have h1 : Real.log (c * ((⌈T⌉₊ : ℝ) + 4) ^ 3) ≤ Real.log (c * (4 * T) ^ 3) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hk4 3) (by linarith))
    have h2 : Real.log (c * (4 * T) ^ 3) = Real.log 2560 + 5 * Real.log N + 3 * Real.log 4
        + 3 * Real.log T := by
      rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity)]
      push_cast; ring
    have h3 : Real.log (2560:ℝ) < 8 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 8]
    have h4 : Real.log (4:ℝ) < 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have h44 : Real.log (4:ℝ) = 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have := Real.log_two_lt_d9; linarith
    rw [hNT]; linarith [h1, h2]
  have hL15' : (1/15:ℝ) ≤ Real.log (15/14) := by
    have := Real.add_one_le_exp (-(1/15:ℝ))
    have h : Real.exp (-(1/15:ℝ)) ≤ 14/15 := by
      have h0 : Real.exp (1/15:ℝ) ≥ 1 + 1/15 := by linarith [Real.add_one_le_exp (1/15:ℝ)]
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have : Real.exp (1/15:ℝ) * Real.exp (-(1/15:ℝ)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1/15:ℝ), Real.exp_pos (-(1/15:ℝ))]
  have hNTp : 0 < Real.log (N * T) := by rw [hNT]; linarith
  have hfin : ((zsetH L (⌈T⌉₊ : ℝ)).ncard : ℝ) * Real.log (15/14) ≤
      (2 * T) * (23 * Real.log (N * T)) := by
    refine hk.2.trans ?_
    have hl0 : 0 ≤ Real.log (c * ((⌈T⌉₊ : ℝ) + 4) ^ 3) := Real.log_nonneg (by
      have : (1:ℝ) ≤ ((⌈T⌉₊ : ℝ) + 4) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith)
    exact mul_le_mul hkT hkey hl0 (by linarith)
  have hcard0 : (0:ℝ) ≤ (zsetH L (⌈T⌉₊ : ℝ)).ncard := by positivity
  have : ((zsetH L (⌈T⌉₊ : ℝ)).ncard : ℝ) ≤ 15 * ((2 * T) * (23 * Real.log (N * T))) := by
    nlinarith
  nlinarith

/-- conjugation symmetry of Dirichlet L-functions. -/
lemma L_conj {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (z : ℂ) :
    DirichletCharacter.LFunction χ (starRingEnd ℂ z) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ⁻¹ z) := by
  have hχi : χ⁻¹ ≠ 1 := nt_inv_ne χ hχ
  set G : ℂ → ℂ := fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ z))
    with hG
  have hGd : Differentiable ℂ G := by
    intro x
    have h1 := ((DirichletCharacter.differentiable_LFunction hχi) (starRingEnd ℂ x)).conj_conj
    rw [Complex.conj_conj] at h1
    exact h1
  have hEq : Set.EqOn G (DirichletCharacter.LFunction χ) Set.univ := by
    have hev : G =ᶠ[nhds (2:ℂ)] DirichletCharacter.LFunction χ := by
      have : ∀ᶠ z in nhds (2 : ℂ), 1 < z.re :=
        (Complex.continuous_re.tendsto (2 : ℂ)).eventually
          (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))
      filter_upwards [this] with w hw
      have hw' : 1 < (starRingEnd ℂ w).re := by simpa using hw
      simp only [hG]
      rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hw', DirichletCharacter.LFunction_eq_LSeries χ hw,
        LSeries, LSeries, Complex.conj_tsum]
      apply tsum_congr
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', map_div₀]
      have hx : ((n : ℂ)).arg ≠ Real.pi := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp]
        rw [Complex.arg_ofReal_of_nonneg (by positivity)]
        exact Real.pi_pos.ne
      have hc : starRingEnd ℂ ((n:ℂ) ^ (starRingEnd ℂ w)) = (n:ℂ) ^ w := by
        rw [Complex.cpow_conj _ _ hx, Complex.conj_conj, Complex.conj_natCast]
      have hs : starRingEnd ℂ (χ⁻¹ (n : ZMod N)) = χ (n : ZMod N) := by
        have := MulChar.star_apply' χ⁻¹ (n : ZMod N)
        rw [inv_inv] at this
        exact this
      rw [hc, hs]
    exact (hGd.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      ((DirichletCharacter.differentiable_LFunction hχ).analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ _) hev
  have := hEq (Set.mem_univ (starRingEnd ℂ z))
  simp only [hG, Complex.conj_conj] at this
  exact this.symm

lemma nt_gf_ne {N : ℕ} (ψ : DirichletCharacter ℂ N) (w : ℂ) (hw : 0 < w.re) :
    ψ.gammaFactor w ≠ 0 := by
  rcases ψ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos hw
  · rw [ho.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

lemma nt_Lam_eq_pos {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (w : ℂ) (hw : 0 < w.re) :
    DirichletCharacter.completedLFunction ψ w =
      ψ.gammaFactor w * DirichletCharacter.LFunction ψ w := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hg := nt_gf_ne ψ w hw
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ w (Or.inl hw0)]
  field_simp

lemma L_reflect {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) :
    DirichletCharacter.LFunction χ (1 - starRingEnd ℂ s) = 0 := by
  have hΛ : DirichletCharacter.completedLFunction χ s = 0 := by
    rw [nt_Lam_eq_pos χ s h0, hz, mul_zero]
  have hfe := hp.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hΛ] at hfe
  have hN0 : ((N:ℂ)) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hpow : (N:ℂ) ^ (1 - s - 1/2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have hΛ1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - s) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hpow
      · exact absurd h' (nt_rootNumber_ne χ hχ hp)
    · exact h
  have hre : 0 < (1 - s).re := by simp; linarith
  have hL1 : DirichletCharacter.LFunction χ⁻¹ (1 - s) = 0 := by
    have hs0 : (1 - s) ≠ 0 := by intro e; rw [e] at hre; simp at hre
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl hs0), hΛ1,
      zero_div]
  have := L_conj χ hχ (1 - s)
  rw [hL1, map_zero, map_sub, map_one] at this
  exact this

/-- FULL-STRIP uniform zero count for primitive χ ≠ 1:
  #{ρ : 0 < Re ρ < 1, 0 < Im ρ ≤ T, L(ρ,χ) = 0} ≤ 1400 T log(N T). -/
theorem nt_gen_3_full {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) (T : ℝ) (hT : 2 ≤ T) :
    ({s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧
        DirichletCharacter.LFunction χ s = 0}.ncard : ℝ) ≤ 1400 * T * Real.log (N * T) := by
  set L := DirichletCharacter.LFunction χ with hLdef
  set S := zsetH L T with hS
  set Bs : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1/2 ∧ 0 < s.im ∧ s.im ≤ T ∧ L s = 0} with hBs
  have hfinS : S.Finite := by
    by_contra hinf
    have hk : (zsetH L (⌈T⌉₊ : ℝ)).Finite := by
      have hsplit : ∀ n : ℕ, zsetH L ((n:ℝ) + 1) ⊆ zsetH L n ∪ winH L n := by
        intro n s ⟨h1, h2, h3, h4, h5⟩
        by_cases him : s.im ≤ n
        · exact Or.inl ⟨h1, h2, h3, him, h5⟩
        · exact Or.inr ⟨h1, h2, lt_of_not_ge him, h4, h5⟩
      have : ∀ k : ℕ, (zsetH L k).Finite := by
        intro k
        induction k with
        | zero =>
          refine Set.finite_empty.subset ?_
          rintro s ⟨_, _, h3, h4, _⟩; push_cast at h4; linarith
        | succ k ih =>
          have e : (((k + 1 : ℕ)) : ℝ) = (k:ℝ) + 1 := by push_cast; ring
          rw [e]
          exact (ih.union (unif_window χ hχ k).1).subset (hsplit k)
      exact this _
    exact hinf (hk.subset (by
      rintro s ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, h4.trans (Nat.le_ceil T), h5⟩))
  have hsub : {s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ L s = 0} ⊆ S ∪ Bs := by
    rintro s ⟨h1, h2, h3, h4, h5⟩
    by_cases hre : 1/2 ≤ s.re
    · exact Or.inl ⟨hre, h2, h3, h4, h5⟩
    · exact Or.inr ⟨h1, lt_of_not_ge hre, h3, h4, h5⟩
  have hBS : Bs.ncard ≤ S.ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun s => 1 - starRingEnd ℂ s) ?_ ?_ hfinS
    · intro s hs
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      refine ⟨by simp; linarith, by simp; linarith, by simpa using h3, by simpa using h4,
        L_reflect χ hχ hp h1 (by linarith) h5⟩
    · intro a _ b _ hab
      have hab' : (1:ℂ) - starRingEnd ℂ a = 1 - starRingEnd ℂ b := hab
      have : starRingEnd ℂ a = starRingEnd ℂ b := by linear_combination -hab'
      simpa using congrArg (starRingEnd ℂ) this
  have hBf : Bs.Finite := by
    refine Set.Finite.of_finite_image (f := fun s => 1 - starRingEnd ℂ s) (hfinS.subset ?_) ?_
    · rintro _ ⟨s, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
      exact ⟨by simp; linarith, by simp; linarith, by simpa using h3, by simpa using h4,
        L_reflect χ hχ hp h1 (by linarith) h5⟩
    · intro a _ b _ hab
      have hab' : (1:ℂ) - starRingEnd ℂ a = 1 - starRingEnd ℂ b := hab
      have : starRingEnd ℂ a = starRingEnd ℂ b := by linear_combination -hab'
      simpa using congrArg (starRingEnd ℂ) this
  have hc := (Set.ncard_le_ncard hsub (hfinS.union hBf)).trans (Set.ncard_union_le S Bs)
  have hc' : ({s : ℂ | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ L s = 0}.ncard : ℝ) ≤
      S.ncard + Bs.ncard := by exact_mod_cast hc
  have hBS' : (Bs.ncard : ℝ) ≤ S.ncard := by exact_mod_cast hBS
  have hu := nt_gen_3_unif χ hχ T hT
  linarith

end NTU

#print axioms nt_gen_3_unif
#print axioms L_conj
#print axioms nt_gen_3_full
