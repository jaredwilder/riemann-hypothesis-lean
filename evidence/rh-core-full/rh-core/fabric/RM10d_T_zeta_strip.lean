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

end EM

open Complex

theorem zeta_growth_raw (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
  have h := EM.zeta_euler_maclaurin 1 le_rfl s h0 h1
  have ht := EM.emTail_bound 1 le_rfl s h0 h1
  have he : EM.emTail 1 s = ∑' k : ℕ, EM.emD (((1:ℕ):ℝ) + k) s := rfl
  rw [h, ← he]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, Nat.cast_zero, zero_add,
    one_cpow, div_one] at ht ⊢
  simp only [Real.one_rpow, mul_one] at ht
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  calc ‖1 + 1 / (s - 1) - EM.emTail 1 s‖ ≤ ‖(1:ℂ)‖ + ‖1 / (s - 1)‖ + ‖EM.emTail 1 s‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
        rw [norm_one, norm_div, norm_one]; linarith

theorem zeta_two_line_lower (γ : ℝ) :
    2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta (2 + (γ:ℂ) * I)‖ := by
  set s : ℂ := 2 + (γ:ℂ) * I with hsdef
  have hre : s.re = 2 := by simp [hsdef]
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := s) (by rw [hre]; norm_num)
  have hnorm : ∀ n : ℕ, ‖1 / ((n:ℂ) + 1 + 1) ^ s‖ = 1 / ((n:ℝ) + 2) ^ (2:ℝ) := by
    intro n
    have : ((n:ℂ) + 1 + 1) = (((n:ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_div, norm_one, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
  have hS : HasSum (fun n : ℕ => 1 / ((n:ℝ) + 2) ^ (2:ℝ)) (Real.pi ^ 2 / 6 - 1) := by
    have h2 := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one] at h2
    norm_num at h2
    convert h2 using 1
    funext n; rw [Real.rpow_two, one_div]
  have hsum : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1 + 1) ^ s) := by
    refine Summable.of_norm ?_
    simp_rw [hnorm]; exact hS.summable
  have hsplit := hsum.tsum_eq_zero_add
  have hsum0 : Summable (fun n : ℕ => 1 / ((n:ℂ) + 1) ^ s) := by
    exact (summable_nat_add_iff 1).mp (by simpa using hsum)
  rw [hz, hsum0.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
  have hb : ‖∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hS.summable)).trans (le_of_eq ?_)
    simp_rw [hnorm]; exact hS.tsum_eq
  have := norm_sub_norm_le (1:ℂ) (-(∑' n : ℕ, 1 / ((n:ℂ) + 1 + 1) ^ s))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

noncomputable def gz : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma gz_of_ne {z : ℂ} (h : z ≠ 1) : gz z = (z - 1) * riemannZeta z := by
  simp [gz, Function.update_of_ne h]

lemma gz_one : gz 1 = 1 := by simp [gz]

lemma gz_eventually {z : ℂ} (h : z ≠ 1) :
    gz =ᶠ[nhds z] (fun s => (s - 1) * riemannZeta s) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gz_of_ne hw

lemma gz_diffAt_ne {z : ℂ} (h : z ≠ 1) : DifferentiableAt ℂ gz z := by
  refine ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta h)).congr_of_eventuallyEq
    (gz_eventually h)

lemma gz_differentiable : Differentiable ℂ gz := by
  intro z
  by_cases h : z = 1
  · subst h
    have hc : ContinuousAt gz 1 := by
      unfold gz
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hc).differentiableAt
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact gz_diffAt_ne hw
  · exact gz_diffAt_ne h

lemma gz_logderiv {z : ℂ} (h : z ≠ 1) (hz : riemannZeta z ≠ 0) :
    -deriv gz z / gz z = -deriv riemannZeta z / riemannZeta z - 1 / (z - 1) := by
  rw [(gz_eventually h).deriv_eq, gz_of_ne h]
  have hd : deriv (fun s => (s - 1) * riemannZeta s) z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    have h0 : HasDerivAt (fun s : ℂ => s - 1) 1 z := (hasDerivAt_id z).sub_const 1
    have := h0.mul (differentiableAt_riemannZeta h).hasDerivAt
    have h2 : HasDerivAt (fun s => (s - 1) * riemannZeta s)
        (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z := this
    rw [h2.deriv]; ring
  rw [hd]
  have h1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

lemma gz_zero {w : ℂ} (h : gz w = 0) : w ≠ 1 ∧ riemannZeta w = 0 := by
  have hw : w ≠ 1 := by rintro rfl; simp [gz_one] at h
  refine ⟨hw, ?_⟩
  rw [gz_of_ne hw] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd (sub_eq_zero.mp h') hw
  · exact h'

/-- Landau / Borel–Carathéodory local zero-sum lemma (Titchmarsh §3.9 Lemma α, general radii),
  stated for an arbitrary analytic function on a closed disk; no zeta in it. Keeps the
  (nonnegative) zero terms: either all dropped, or one kept. -/
def LandauLemma : Prop :=
  ∀ r1 r2 R : ℝ, 0 < r1 → r1 < r2 → r2 < R → ∃ K : ℝ, ∀ (f : ℂ → ℂ) (s0 : ℂ) (M : ℝ),
    AnalyticOnNhd ℂ f (Metric.closedBall s0 R) → f s0 ≠ 0 →
    (∀ w ∈ Metric.closedBall s0 R, ‖f w‖ ≤ Real.exp M * ‖f s0‖) →
    ∀ z : ℂ, ‖z - s0‖ ≤ r1 → (∀ w ∈ Metric.closedBall s0 r2, f w = 0 → w.re < z.re) →
      (-deriv f z / f z).re ≤ K * (M + 1) ∧
      ∀ ρ ∈ Metric.closedBall s0 r2, f ρ = 0 →
        (-deriv f z / f z).re ≤ K * (M + 1) - (1 / (z - ρ)).re

lemma gz_disk_bound (γ : ℝ) (hγ : 2 ≤ |γ|) :
    ∀ w ∈ Metric.closedBall ((2:ℂ) + (γ:ℂ) * I) (9/5),
      ‖gz w‖ ≤ Real.exp (Real.log (250 * |γ|)) * ‖gz ((2:ℂ) + (γ:ℂ) * I)‖ := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  have hγ0 : 0 < |γ| := by linarith
  rw [Real.exp_log (by positivity)]
  have hre := Complex.abs_re_le_norm (w - s0)
  have him := Complex.abs_im_le_norm (w - s0)
  have hre' : (w - s0).re = w.re - 2 := by simp [hs0]
  have him' : (w - s0).im = w.im - γ := by simp [hs0]
  rw [hre'] at hre; rw [him'] at him
  have hwre1 : 1/5 ≤ w.re := by have := (abs_le.mp (hre.trans hw)).1; linarith
  have hwim : 1/5 ≤ |w.im| := by
    have h1 : |γ| ≤ |w.im| + |w.im - γ| := by
      have := abs_sub_abs_le_abs_sub γ w.im
      rw [abs_sub_comm γ w.im] at this; linarith
    linarith
  have hw1 : w ≠ 1 := by
    intro h; rw [h] at hwim; simp at hwim; linarith
  have hnw : ‖w‖ ≤ |γ| + 4 := by
    have h1 : ‖w‖ ≤ ‖s0‖ + ‖w - s0‖ := by
      have := norm_add_le s0 (w - s0); simpa using this
    have h2 : ‖s0‖ ≤ 2 + |γ| := by
      rw [hs0]; refine (norm_add_le _ _).trans ?_
      simp
    linarith
  have hwm1 : 1/5 ≤ ‖w - 1‖ := by
    have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
  have hwm1' : ‖w - 1‖ ≤ |γ| + 5 := by
    have := norm_sub_le w 1; rw [norm_one] at this; linarith
  have hz := zeta_growth_raw w (by linarith) hw1
  have hz2 : ‖riemannZeta w‖ ≤ 5 * |γ| + 26 := by
    have a : 1 / ‖w - 1‖ ≤ 5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have b : ‖w‖ / w.re ≤ 5 * (|γ| + 4) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ ‖w‖ := norm_nonneg _
      nlinarith
    linarith
  have hg : ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := by
    rw [gz_of_ne hw1, norm_mul]
    exact mul_le_mul hwm1' hz2 (norm_nonneg _) (by linarith)
  have hs01 : s0 ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
  have hlow := zeta_two_line_lower γ
  have hpi := Real.pi_lt_d2
  have hc : (0.346:ℝ) ≤ 2 - Real.pi ^ 2 / 6 := by nlinarith [Real.pi_pos]
  have hn1 : |γ| ≤ ‖s0 - 1‖ := by
    have := Complex.abs_im_le_norm (s0 - 1); simpa [hs0] using this
  have hgs0 : |γ| * 0.346 ≤ ‖gz s0‖ := by
    rw [gz_of_ne hs01, norm_mul]
    exact mul_le_mul hn1 (hc.trans hlow) (by norm_num) (norm_nonneg _)
  calc ‖gz w‖ ≤ (|γ| + 5) * (5 * |γ| + 26) := hg
    _ ≤ 250 * |γ| * (|γ| * 0.346) := by nlinarith
    _ ≤ 250 * |γ| * ‖gz s0‖ := by gcongr

noncomputable def zH (s : ℂ) : ℂ :=
  ((s - 1) * (completedRiemannZeta₀ s - 1 / s) + 1) / Complex.Gammaℝ s

lemma gammaR_diffAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s := by
    refine DifferentiableAt.comp (g := Complex.Gamma) (f := fun s : ℂ => s / 2) s ?_ (by fun_prop)
    refine Complex.differentiableAt_Gamma _ (fun m hm => ?_)
    have := congrArg Complex.re hm
    simp at this
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) :=
    funext Complex.Gammaℝ_def
  rw [e]; exact h1.mul h2

lemma zH_diffOn : DifferentiableOn ℂ zH {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs'
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold zH
  refine DifferentiableAt.div ?_ (gammaR_diffAt hs') (Complex.Gammaℝ_ne_zero_of_re_pos hs')
  have := differentiable_completedZeta₀ s
  fun_prop (disch := exact hs0)

lemma zeta_eq_zH {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) : riemannZeta s = zH s / (s - 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hs1' : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  rw [riemannZeta_def_of_ne_zero hs0, completedRiemannZeta_eq, zH]
  field_simp
  ring

lemma zH_one : zH 1 = 1 := by simp [zH, Complex.Gammaℝ_one]

lemma zH_ne_zero_real {σ : ℝ} (h1 : 1 ≤ σ) : zH (σ:ℂ) ≠ 0 := by
  rcases h1.eq_or_lt with h | h
  · subst h; simp [zH_one]
  · intro hz
    have hre : 0 < ((σ:ℂ)).re := by simp; linarith
    have hne : (σ:ℂ) ≠ 1 := by
      intro e; have := congrArg Complex.re e; simp at this; linarith
    have := zeta_eq_zH hre hne
    rw [hz, zero_div] at this
    exact riemannZeta_ne_zero_of_one_le_re (s := (σ:ℂ)) (by simp; linarith) this

lemma zH_deriv_cont : ContinuousOn (deriv zH) {s : ℂ | 0 < s.re} := by
  have hop : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((zH_diffOn.analyticOnNhd hop).deriv).continuousOn

lemma neg_logderiv_eq {σ : ℝ} (h1 : 1 < σ) :
    -deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)
      = 1 / ((σ:ℂ) - 1) - deriv zH (σ:ℂ) / zH (σ:ℂ) := by
  have hre : 0 < ((σ:ℂ)).re := by simp; linarith
  have hne : (σ:ℂ) - 1 ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; linarith
  have hzH : zH (σ:ℂ) ≠ 0 := zH_ne_zero_real h1.le
  have hU : {s : ℂ | 0 < s.re ∧ s ≠ 1} ∈ nhds (σ:ℂ) := by
    have o1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have o2 : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    exact (o1.inter o2).mem_nhds ⟨hre, by intro e; have := congrArg Complex.re e; simp at this; linarith⟩
  have hev : riemannZeta =ᶠ[nhds (σ:ℂ)] fun s => zH s / (s - 1) := by
    filter_upwards [hU] with s hs using zeta_eq_zH hs.1 hs.2
  have hd : DifferentiableAt ℂ zH (σ:ℂ) := zH_diffOn.differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre)
  have hder : HasDerivAt (fun s => zH s / (s - 1))
      ((deriv zH (σ:ℂ) * ((σ:ℂ) - 1) - zH (σ:ℂ) * 1) / ((σ:ℂ) - 1) ^ 2) (σ:ℂ) :=
    hd.hasDerivAt.div ((hasDerivAt_id _).sub_const 1) hne
  rw [hev.deriv_eq, hder.deriv, hev.eq_of_nhds]
  field_simp
  ring

theorem zetaHyp1_proof : ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1 := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1:ℝ) 2) := isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Set.Icc (1:ℝ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    rintro _ ⟨x, hx, rfl⟩; simp; linarith [hx.1]
  have hc : ContinuousOn (fun s => deriv zH s / zH s) (Complex.ofReal '' Set.Icc (1:ℝ) 2) := by
    refine ContinuousOn.div (zH_deriv_cont.mono hsub) ((zH_diffOn.continuousOn).mono hsub) ?_
    rintro _ ⟨x, hx, rfl⟩; exact zH_ne_zero_real hx.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun σ h1 h2 => ?_⟩
  rw [neg_logderiv_eq h1]
  have hb := hM (σ:ℂ) ⟨σ, ⟨h1.le, h2⟩, rfl⟩
  have hre : (deriv zH (σ:ℂ) / zH (σ:ℂ)).re ≥ -M := by
    have := Complex.abs_re_le_norm (deriv zH (σ:ℂ) / zH (σ:ℂ))
    have := neg_abs_le (deriv zH (σ:ℂ) / zH (σ:ℂ)).re
    linarith
  have hr : (1 / ((σ:ℂ) - 1)).re = 1 / (σ - 1) := by
    have : (1 / ((σ:ℂ) - 1)) = ((1 / (σ - 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [Complex.sub_re, hr]; linarith


open Real

theorem L1_trig' (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 + Real.cos θ)]

lemma lam_term_re (σ t : ℝ) (n : ℕ) :
    (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re
      = ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n:ℝ) ≠ 0 := by positivity
    have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [LSeries.term_of_ne_zero hn.ne', Complex.cpow_def_of_ne_zero hnc, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
    rw [Complex.re_ofReal_mul, Complex.exp_re, Real.rpow_def_of_pos (by positivity)]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [Real.cos_neg]
    ring_nf


lemma neg_logderiv_re (σ t : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n)) ∧
    (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      = ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  have hre : 1 < ((σ:ℂ) + t * Complex.I).re := by simpa using hσ
  have hs := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  have hsum : Summable (fun n : ℕ => (LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) ((σ:ℂ) + t * Complex.I) n).re) :=
    hs.mapL Complex.reCLM
  simp_rw [lam_term_re] at hsum
  refine ⟨hsum, ?_⟩
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries,
    Complex.re_tsum hs]
  exact tsum_congr (fun n => lam_term_re σ t n)

theorem logderiv_341 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re
      + 4 * (-deriv riemannZeta ((σ:ℂ) + t * Complex.I) / riemannZeta ((σ:ℂ) + t * Complex.I)).re
      + (-deriv riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I) / riemannZeta ((σ:ℂ) + (2*t:ℝ) * Complex.I)).re := by
  have h0 := neg_logderiv_re σ 0 hσ
  have h1 := neg_logderiv_re σ t hσ
  have h2 := neg_logderiv_re σ (2*t) hσ
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul, Real.cos_zero, mul_one] at h0
  rw [h0.2, h1.2, h2.2, ← tsum_mul_left, ← tsum_mul_left,
    ← (h0.1.mul_left 3).tsum_add (h1.1.mul_left 4),
    ← ((h0.1.mul_left 3).add (h1.1.mul_left 4)).tsum_add h2.1]
  refine tsum_nonneg (fun n => ?_)
  have hc := L1_trig' (t * Real.log n)
  have hp : 0 ≤ ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have : 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
      = (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ)) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
    rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring]; ring
  show 0 ≤ 3 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ))
      + 4 * (ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (t * Real.log n))
      + ArithmeticFunction.vonMangoldt n * (n:ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)
  rw [this]; exact mul_nonneg hp hc


def ZetaHyp1 : Prop := ∃ C1 : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta (σ:ℂ) / riemannZeta (σ:ℂ)).re ≤ 1 / (σ - 1) + C1

def ZetaHyp3 : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ β : ℝ, 1 < σ → σ ≤ 2 → β < σ →
  riemannZeta ((β:ℂ) + (γ:ℂ) * Complex.I) = 0 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ| - 1 / (σ - β)

def ZetaHyp3b : Prop := ∃ C : ℝ, ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
  (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * Complex.I)).re
    ≤ C * Real.log |γ|

theorem zeta_zero_free_of_hyp (H1 : ZetaHyp1) (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  obtain ⟨C1, h1⟩ := H1
  obtain ⟨C3, h3⟩ := H3
  obtain ⟨C4, h4⟩ := H3b
  set K : ℝ := 6 * |C1| + 4 * |C3| + 2 * |C4| + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg C1; have := abs_nonneg C3; have := abs_nonneg C4; linarith
  have hKpos : 0 < K := by linarith
  refine ⟨1 / (14 * K), by positivity, ?_⟩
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
  have hale : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]; nlinarith
  set σ : ℝ := 1 + a with hσ
  have hσ2 : σ ≤ 2 := by linarith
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
  have hC4 : C4 * Real.log |2 * t| ≤ |C4| * (2 * L) := by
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


theorem zeta_zero_free_region_of_hyp3 (H3 : ZetaHyp3) (H3b : ZetaHyp3b) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_of_hyp zetaHyp1_proof H3 H3b


lemma log_bounds (γ : ℝ) (hγ : 2 ≤ |γ|) :
    1/2 ≤ Real.log |γ| ∧ Real.log (250 * |γ|) + 1 ≤ 15 * Real.log |γ| := by
  have hl2 : 1/2 ≤ Real.log |γ| := by
    have := Real.log_le_log (by norm_num) hγ
    have := Real.log_two_gt_d9; linarith
  refine ⟨hl2, ?_⟩
  have h250 : Real.log 250 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) (by linarith : (2.7:ℝ) ≤ Real.exp 1) 6]
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith

lemma landau_zeta_core (HL : LandauLemma) : ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : ℝ, 2 ≤ |γ| → ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
    (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re ≤ C * Real.log |γ| ∧
    ∀ β : ℝ, |2 - β| ≤ 7/5 → β < σ → riemannZeta ((β:ℂ) + (γ:ℂ) * I) = 0 →
      (-deriv riemannZeta ((σ:ℂ) + (γ:ℂ) * I) / riemannZeta ((σ:ℂ) + (γ:ℂ) * I)).re
        ≤ C * Real.log |γ| - 1 / (σ - β) := by
  obtain ⟨K, hK⟩ := HL 1 (7/5) (9/5) one_pos (by norm_num) (by norm_num)
  refine ⟨15 * |K| + 1, by positivity, ?_⟩
  intro γ hγ σ hσ1 hσ2
  set s0 : ℂ := (2:ℂ) + (γ:ℂ) * I with hs0
  set z : ℂ := (σ:ℂ) + (γ:ℂ) * I with hz
  obtain ⟨hl2, hlM⟩ := log_bounds γ hγ
  have hγ0 : 0 < |γ| := by linarith
  have hgs0 : gz s0 ≠ 0 := by
    have := gz_disk_bound γ hγ s0 (Metric.mem_closedBall_self (by norm_num))
    intro h; rw [h] at this
    have hs01 : s0 ≠ 1 := by
      intro h'; have := congrArg Complex.im h'; simp [hs0] at this; rw [this] at hγ; simp at hγ; linarith
    rw [gz_of_ne hs01] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact hs01 (sub_eq_zero.mp h')
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [hs0]) h'
  have han : AnalyticOnNhd ℂ gz (Metric.closedBall s0 (9/5)) :=
    fun w _ => gz_differentiable.analyticAt w
  have hzs : z - s0 = ((σ - 2 : ℝ) : ℂ) := by rw [hz, hs0]; push_cast; ring
  have hzd : ‖z - s0‖ ≤ 1 := by
    rw [hzs, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hzre : z.re = σ := by simp [hz]
  have hzeros : ∀ w ∈ Metric.closedBall s0 (7/5), gz w = 0 → w.re < z.re := by
    intro w _ hw0
    obtain ⟨_, hzw⟩ := gz_zero hw0
    rw [hzre]
    by_contra hc
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hzw
  obtain ⟨hA, hB⟩ := hK gz s0 _ han hgs0 (gz_disk_bound γ hγ) z hzd hzeros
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
  have hKM : K * (Real.log (250 * |γ|) + 1) ≤ 15 * |K| * Real.log |γ| := by
    have h0 : 0 ≤ Real.log (250 * |γ|) + 1 := by
      have := Real.log_nonneg (by nlinarith : (1:ℝ) ≤ 250 * |γ|); linarith
    calc K * (Real.log (250 * |γ|) + 1) ≤ |K| * (Real.log (250 * |γ|) + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * (15 * Real.log |γ|) := mul_le_mul_of_nonneg_left hlM (abs_nonneg K)
      _ = 15 * |K| * Real.log |γ| := by ring
  refine ⟨?_, ?_⟩
  · rw [hlog]; nlinarith
  · intro β hβ hβσ hβz
    set ρ : ℂ := (β:ℂ) + (γ:ℂ) * I with hρ
    have hρs : ρ - s0 = ((β - 2 : ℝ) : ℂ) := by rw [hρ, hs0]; push_cast; ring
    have hρm : ρ ∈ Metric.closedBall s0 (7/5) := by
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

theorem zetaHyp3b_of_landau (HL : LandauLemma) : ZetaHyp3b := by
  obtain ⟨C, _, hC⟩ := landau_zeta_core HL
  exact ⟨C, fun γ hγ σ h1 h2 => (hC γ hγ σ h1 h2).1⟩

theorem zetaHyp3_of_landau (HL : LandauLemma) : ZetaHyp3 := by
  obtain ⟨C, hC0, hC⟩ := landau_zeta_core HL
  refine ⟨C + 6, fun γ hγ σ β h1 h2 hβσ hβz => ?_⟩
  obtain ⟨hl2, _⟩ := log_bounds γ hγ
  obtain ⟨hA, hB⟩ := hC γ hγ σ h1 h2
  by_cases hβ : |2 - β| ≤ 7/5
  · have := hB β hβ hβσ hβz
    have : 0 ≤ 6 * Real.log |γ| := by linarith
    nlinarith
  · have hβ' : β < 3/5 := by
      by_contra hc; push_neg at hc
      exact hβ (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hpos : 0 < σ - β := by linarith
    have hinv : 1 / (σ - β) ≤ 5/2 := by
      rw [div_le_iff₀ hpos]; linarith
    nlinarith

/-- The classical de la Vallée-Poussin zero-free region, modulo ONLY the zeta-free
  Landau/Borel–Carathéodory disk lemma. -/
theorem zeta_zero_free_region_of_landau (HL : LandauLemma) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ t : ℝ, 2 ≤ |t| → 1 - c / Real.log |t| < σ →
      riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  zeta_zero_free_region_of_hyp3 (zetaHyp3_of_landau HL) (zetaHyp3b_of_landau HL)


namespace EM

/-- each Euler-Maclaurin block is a nonnegative real at real s = σ > 0 -/
theorem RM01_emD_real_nonneg (a σ : ℝ) (ha : 0 < a) (hσ : 0 < σ) (h1 : σ ≠ 1) :
    0 ≤ (emD a (σ:ℂ)).re ∧ (emD a (σ:ℂ)).im = 0 := by
  have hs : (σ:ℂ) ≠ 1 := by exact_mod_cast h1
  rw [emD_integral a ha (σ:ℂ) hs]
  have hI : (∫ u in a..(a+1), (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-(σ:ℂ) - 1))
      = ((∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu0 : 0 < u := by
      rw [Set.uIcc_of_le (by linarith)] at hu
      linarith [hu.1]
    simp only [Complex.ofReal_mul]
    congr 1
    rw [show (-(σ:ℂ) - 1) = (((-σ - 1 : ℝ)) : ℂ) by push_cast; ring]
    exact (Complex.ofReal_cpow hu0.le _).symm
  have hnn : 0 ≤ ∫ u in a..(a+1), (u - a) * u ^ (-σ - 1) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u hu
    exact mul_nonneg (by linarith [hu.1]) (Real.rpow_nonneg (by linarith [hu.1]) _)
  rw [hI, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_nonneg hσ.le hnn

/-- W4 whole: zeta has no real zeros in (0,1); in fact ζ(σ) ≤ σ/(σ-1) < 0. -/
theorem RM01_zeta_real_unit_interval (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs1 : (σ:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hre : 0 < (σ:ℂ).re := by simpa using h0
  have hEM := zeta_euler_maclaurin 1 le_rfl (σ:ℂ) hre hs1
  have hsum : Summable (fun k : ℕ => emD (((1:ℕ):ℝ) + k) (σ:ℂ)) := emTail_summable 1 le_rfl _ hre hs1
  have htail : 0 ≤ (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [Complex.re_tsum hsum]
    exact tsum_nonneg (fun k => (RM01_emD_real_nonneg _ σ (by positivity) h0 h1.ne).1)
  intro hz
  have hEM' : riemannZeta (σ:ℂ) = (((1 + 1 / (σ - 1) : ℝ)) : ℂ)
      - ∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ) := by
    rw [hEM]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_one, Complex.one_cpow, div_one]
    push_cast
    ring
  have hval : (riemannZeta (σ:ℂ)).re = 1 + 1 / (σ - 1) - (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re := by
    rw [hEM', Complex.sub_re, Complex.ofReal_re]
  have hneg : 1 + 1 / (σ - 1) < 0 := by
    have hc : σ - 1 < 0 := by linarith
    have : 1 / (σ - 1) < -1 := by
      rw [div_lt_iff_of_neg hc]
      linarith
    linarith
  rw [hz, Complex.zero_re] at hval
  set T := (∑' k : ℕ, emD (((1:ℕ):ℝ) + k) (σ:ℂ)).re with hT
  have key : (0:ℝ) = (1 + 1 / (σ - 1)) - T := hval
  have : (1 + 1 / (σ - 1)) - T < 0 := by linarith [htail, hneg]
  rw [← key] at this
  exact lt_irrefl 0 this

end EM

open Filter Topology

/-- zeta has no zeros on a thin half-strip around the real ray (a, ∞), a > 0 (s = 1 excluded). -/
theorem RM10_zeta_strip (a : ℝ) (ha : 0 < a) :
    ∃ η > 0, ∀ s : ℂ, a - η < s.re → |s.im| < η → s ≠ 1 → riemannZeta s ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have hx : ∀ n : ℕ, ∃ s : ℂ, a - 1 / ((n:ℝ) + 1) < s.re ∧ |s.im| < 1 / ((n:ℝ) + 1) ∧ s ≠ 1 ∧
      riemannZeta s = 0 := fun n => hcon _ (by positivity)
  choose x hxre hxim hx1 hx0 using hx
  have hxlt : ∀ n, (x n).re < 1 := fun n => by
    by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h (hx0 n)
  have hinv : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hB : ∀ n, x n ∈ Metric.closedBall (0:ℂ) (|a| + 3) := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im (x n)
    have hre : |(x n).re| ≤ |a| + 2 := by
      rw [abs_le]; constructor
      · have := hxre n; have := hinv n; have := neg_abs_le a; linarith
      · have := hxlt n; have := abs_nonneg a; linarith
    have him : |(x n).im| ≤ 1 := (hxim n).le.trans (hinv n)
    linarith
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hB
  have hre_lim : Tendsto (fun n => (x (φ n)).re) atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hlim
  have him_lim : Tendsto (fun n => (x (φ n)).im) atTop (𝓝 L.im) :=
    (Complex.continuous_im.tendsto L).comp hlim
  have hε : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hLre_ge : a ≤ L.re := by
    have h : Tendsto (fun n => a - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (a - 0)) := tendsto_const_nhds.sub hε
    rw [sub_zero] at h
    exact le_of_tendsto_of_tendsto h hre_lim (Eventually.of_forall fun n => (hxre (φ n)).le)
  have hLre_le : L.re ≤ 1 := le_of_tendsto hre_lim (Eventually.of_forall fun n => (hxlt (φ n)).le)
  have hLim : L.im = 0 := by
    have habs : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 0) :=
      squeeze_zero (fun n => abs_nonneg _) (fun n => (hxim (φ n)).le) hε
    have h2 : Tendsto (fun n => |(x (φ n)).im|) atTop (𝓝 |L.im|) := (continuous_abs.tendsto _).comp him_lim
    exact abs_eq_zero.1 (tendsto_nhds_unique h2 habs)
  rcases hLre_le.lt_or_eq with hlt | heq
  · have hL : L = ((L.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hLim])
    have hL1 : L ≠ 1 := by intro e; rw [e] at hlt; simp at hlt
    have hcont : ContinuousAt riemannZeta L := (differentiableAt_riemannZeta hL1).continuousAt
    have hz : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 (riemannZeta L)) := hcont.tendsto.comp hlim
    have hz' : Tendsto (fun n => riemannZeta (x (φ n))) atTop (𝓝 0) := by
      simp only [hx0]; exact tendsto_const_nhds
    have hz0 : riemannZeta L = 0 := tendsto_nhds_unique hz hz'
    rw [hL] at hz0
    exact EM.RM01_zeta_real_unit_interval L.re (by linarith) hlt hz0
  · have hL : L = 1 := Complex.ext (by simp [heq]) (by simp [hLim])
    rw [hL] at hlim
    rw [heq] at hre_lim
    have hn : ∀ᶠ n in atTop, ‖x (φ n) - 1‖ < 1 / 2 :=
      (tendsto_iff_norm_sub_tendsto_zero.1 hlim).eventually (gt_mem_nhds (by norm_num))
    have hr : ∀ᶠ n in atTop, (1:ℝ) / 2 < (x (φ n)).re := hre_lim.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hn.and hr).exists
    exact EM.zeta_ne_zero_of_norm_sub_one_le (x (φ n)) (by linarith) (hx1 _) (by linarith) (hx0 _)

#print axioms RM10_zeta_strip
