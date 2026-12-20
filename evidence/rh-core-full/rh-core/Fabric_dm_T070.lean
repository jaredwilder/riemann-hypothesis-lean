import Mathlib
open Complex

namespace EM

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

/-! ## DMSL rh_boxes: generic N-term Euler–Maclaurin box machinery (oracle/dmsl/rh_boxes.py) -/

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t
def critN (N : ℕ) (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 < σ^2*(PRe N σ t^2 + PIm N σ t^2)
def ZC (σ t : ℝ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ critN N σ t

theorem ncpow_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨rr n s.re s.im, -ii n s.re s.im⟩ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg hn'.le
  unfold rr ii
  rw [Real.rpow_def_of_pos hn']
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

theorem term_re (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).re = rr (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem term_im (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).im = -ii (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem zeta_ne_zero_crit (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hC : critN N s.re s.im) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt N hN s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set P : ℂ := (s-1) * S + (N:ℂ) * (N:ℂ)^(-s) with hP
  have hX : S + (N : ℂ) ^ (1 - s) / (s - 1) = P / (s-1) := by
    rw [hP, Complex.cpow_sub _ _ hNe, Complex.cpow_one, Complex.cpow_neg]
    field_simp
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw := ncpow_eq N hN0 s
  have hPre : P.re = PRe N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PRe; ring
  have hPim : P.im = PIm N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PIm; ring
  rw [hX, norm_div]
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have hQ : ‖P‖^2 = PRe N s.re s.im ^2 + PIm N s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have : (‖s‖ * (N:ℝ) ^ (-s.re) * ‖s - 1‖)^2
      = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((N:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold critN at hC
  linarith

theorem rr_neg (n : ℕ) (σ t : ℝ) : rr n σ (-t) = rr n σ t := by
  unfold rr; rw [neg_mul, Real.cos_neg]
theorem ii_neg (n : ℕ) (σ t : ℝ) : ii n σ (-t) = -ii n σ t := by
  unfold ii; rw [neg_mul, Real.sin_neg]; ring
theorem SR_neg (N : ℕ) (σ t : ℝ) : SR N σ (-t) = SR N σ t := by
  unfold SR; exact Finset.sum_congr rfl (fun k _ => rr_neg _ _ _)
theorem SI_neg (N : ℕ) (σ t : ℝ) : SI N σ (-t) = -SI N σ t := by
  unfold SI; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => ii_neg _ _ _)
theorem crit_neg {N : ℕ} {σ t : ℝ} (h : critN N σ t) : critN N σ (-t) := by
  unfold critN PRe PIm at *
  rw [SR_neg, SI_neg, rr_neg, ii_neg]
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h (by ring))

theorem zeta_of_ZC (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (h : ZC s.re |s.im|) :
    riemannZeta s ≠ 0 := by
  obtain ⟨N, hN, hC⟩ := h
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  apply zeta_ne_zero_crit N hN s h0 hs1
  rcases abs_cases s.im with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hC; exact hC
  · rw [he] at hC; have := crit_neg hC; rwa [neg_neg] at this

theorem iadd (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a + c ∧ b + d ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨by linarith [hx.1, hy.1, h.1], by linarith [hx.2, hy.2, h.2]⟩
theorem isub (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a - d ∧ b - c ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨by linarith [hx.1, hy.2, h.1], by linarith [hx.2, hy.1, h.2]⟩
theorem icmul (lo hi c : ℝ) (hc : 0 ≤ c) {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (h : lo ≤ c * a ∧ c * b ≤ hi) : lo ≤ c * x ∧ c * x ≤ hi :=
  ⟨le_trans h.1 (mul_le_mul_of_nonneg_left hx.1 hc), le_trans (mul_le_mul_of_nonneg_left hx.2 hc) h.2⟩
theorem imul_nn (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ 0 ≤ c ∧ lo ≤ a * c ∧ b * d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · exact le_trans h2 (mul_le_mul hx.1 hy.1 h1 (by linarith [hx.1]))
  · exact le_trans (mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by linarith [hx.1, hx.2])) h3
theorem imul_px (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ lo ≤ a*c ∧ lo ≤ b*c ∧ a*d ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : 0 ≤ x := le_trans h0 hx1
  have e1 : x*c ≤ x*y := mul_le_mul_of_nonneg_left hy1 hx0
  have e2 : x*y ≤ x*d := mul_le_mul_of_nonneg_left hy2 hx0
  constructor
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx1 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hc; linarith
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx2 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hd; linarith
theorem imul_py (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ c ∧ lo ≤ a*c ∧ lo ≤ a*d ∧ b*c ≤ hi ∧ b*d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hy0 : 0 ≤ y := le_trans h0 hy1
  have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
  have e2 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
  constructor
  · rcases le_total 0 a with ha | ha
    · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
    · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
  · rcases le_total 0 b with hb | hb
    · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
    · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
theorem imul_nx (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : b ≤ 0 ∧ lo ≤ a*d ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ b*c ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨h0, g1, g2, g3, g4⟩ := h
  have hx0 : x ≤ 0 := le_trans hx2 h0
  have e1 : x*d ≤ x*y := mul_le_mul_of_nonpos_left hy2 hx0
  have e2 : x*y ≤ x*c := mul_le_mul_of_nonpos_left hy1 hx0
  constructor
  · rcases le_total 0 d with hd | hd
    · have := mul_le_mul_of_nonneg_right hx1 hd; linarith
    · have := mul_le_mul_of_nonpos_right hx2 hd; linarith
  · rcases le_total 0 c with hc | hc
    · have := mul_le_mul_of_nonneg_right hx2 hc; linarith
    · have := mul_le_mul_of_nonpos_right hx1 hc; linarith
theorem imul (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a*c ∧ lo ≤ a*d ∧ lo ≤ b*c ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ a*d ≤ hi ∧ b*c ≤ hi ∧ b*d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
    · have e1 : b*y ≤ x*y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy1 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy2 hb; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
    · have e1 : x*y ≤ a*y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy2 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy1 ha; linarith

theorem SR_one (σ t : ℝ) : SR 1 σ t = 1 := by simp [SR, rr]
theorem SI_one (σ t : ℝ) : SI 1 σ t = 0 := by simp [SI, ii]
theorem SR_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SR n σ t ∧ SR n σ t ≤ hi1)
    (hr : lo2 ≤ rr (n+1) σ t ∧ rr (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SR (n+1) σ t ∧ SR (n+1) σ t ≤ hi := by
  have e : SR (n+1) σ t = SR n σ t + rr (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc
theorem SI_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SI n σ t ∧ SI n σ t ≤ hi1)
    (hr : lo2 ≤ ii (n+1) σ t ∧ ii (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SI (n+1) σ t ∧ SI (n+1) σ t ≤ hi := by
  have e : SI (n+1) σ t = SI n σ t + ii (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc

theorem rpow_key (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 0 < m) (k : ℕ) :
    ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
  have hn0 : (0:ℝ) < n := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                             linarith
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
  rw [this, Real.rpow_neg hn0.le, Real.rpow_natCast]; simp

theorem rpow_lo (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (kb m : ℕ) (q0 : ℝ) (hm : 0 < m)
    (hb : b = (kb:ℝ)/m) (hq0 : 0 ≤ q0) (h0 : q0^m * (n:ℝ)^kb ≤ 1) : q0 ≤ (n:ℝ)^(-b) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^kb := by positivity
  rw [hb]
  have hp : 0 ≤ (n:ℝ)^(-((kb:ℝ)/m)) := by positivity
  by_contra hc
  have hc' : (n:ℝ)^(-((kb:ℝ)/m)) < q0 := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hp (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm kb] at this
  have h3 : q0^m ≤ 1 / (n:ℝ)^kb := by rw [le_div_iff₀ hpk]; exact h0
  linarith

theorem rpow_hi (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ka m : ℕ) (q1 : ℝ) (hm : 0 < m)
    (ha : a = (ka:ℝ)/m) (hq1 : 0 ≤ q1) (h1 : 1 ≤ q1^m * (n:ℝ)^ka) : (n:ℝ)^(-a) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpk : (0:ℝ) < (n:ℝ)^ka := by positivity
  rw [ha]
  by_contra hc
  have hc' : q1 < (n:ℝ)^(-((ka:ℝ)/m)) := not_le.1 hc
  have := pow_lt_pow_left₀ hc' hq1 (Nat.pos_iff_ne_zero.1 hm)
  rw [rpow_key n hn m hm ka] at this
  have h3 : 1 / (n:ℝ)^ka ≤ q1^m := by rw [div_le_iff₀ hpk]; linarith
  linarith

theorem rpow_mid (n : ℕ) (hn : 1 ≤ n) {σ a b q0 q1 : ℝ} (hlo : q0 ≤ (n:ℝ)^(-b)) (hhi : (n:ℝ)^(-a) ≤ q1)
    (h1 : a ≤ σ) (h2 : σ ≤ b) : q0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)),
    le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi⟩

theorem log_next (k : ℕ) (hk : 1 ≤ k) (K : ℕ) (lo hi lo' hi' : ℝ)
    (h1 : lo ≤ Real.log (k:ℝ)) (h2 : Real.log (k:ℝ) ≤ hi)
    (h3 : lo' ≤ lo + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      - (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)))
    (h4 : hi + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      + (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)) ≤ hi') :
    lo' ≤ Real.log ((k+1:ℕ):ℝ) ∧ Real.log ((k+1:ℕ):ℝ) ≤ hi' := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) + 1 ≠ 0 := by positivity
  set x : ℝ := 1/((k:ℝ)+1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1) K
  rw [abs_of_pos hx0] at hb
  have hl : Real.log (1 - x) = Real.log (k:ℝ) - Real.log ((k+1:ℕ):ℝ) := by
    have e : 1 - x = (k:ℝ) / ((k+1:ℕ):ℝ) := by
      rw [hx]; push_cast; field_simp <;> ring
    have hkp : (0:ℝ) < ((k+1:ℕ):ℝ) := by push_cast; linarith
    rw [e, Real.log_div (ne_of_gt (by linarith)) hkp.ne']
  rw [hl] at hb
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

noncomputable def Cp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j) / ((2*j).factorial : ℝ)
noncomputable def Sp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j+1) / ((2*j+1).factorial : ℝ)

theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (2*n), f m = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem pI_pow_even (p : ℝ) (j : ℕ) : ((p:ℂ)*Complex.I)^(2*j) = (((-1:ℝ)^j * p^(2*j) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring

theorem cs_taylor (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 20) :
    |Real.cos p - Cp p| ≤ p^40 / (Nat.factorial 40) * 2 ∧
    |Real.sin p - Sp p| ≤ p^40 / (Nat.factorial 40) * 2 := by
  have hn : ‖(p:ℂ)*Complex.I‖ = p := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hp0]
  have hb := Complex.exp_bound' (x := (p:ℂ) * Complex.I) (n := 40) (by rw [hn]; norm_num; linarith)
  rw [hn] at hb
  have hs : ∑ m ∈ Finset.range 40, ((p:ℂ)*Complex.I)^m / (m.factorial : ℂ)
      = ((Cp p : ℝ) : ℂ) + ((Sp p : ℝ) : ℂ) * Complex.I := by
    rw [show (40:ℕ) = 2*20 from rfl, sum_even_odd]
    unfold Cp Sp
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, pI_pow_even]
    push_cast
    ring
  have he : Complex.exp ((p:ℂ)*Complex.I) = ((Real.cos p : ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hs, he] at hb
  have hre : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).re
      = Real.cos p - Cp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).im
      = Real.sin p - Sp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  constructor
  · rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hb
  · rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hb

theorem cs_pt (p cl ch sl sh : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 20)
    (h : cl ≤ Cp p - p^40 / (Nat.factorial 40) * 2 ∧ Cp p + p^40 / (Nat.factorial 40) * 2 ≤ ch ∧
         sl ≤ Sp p - p^40 / (Nat.factorial 40) * 2 ∧ Sp p + p^40 / (Nat.factorial 40) * 2 ≤ sh) :
    (cl ≤ Real.cos p ∧ Real.cos p ≤ ch) ∧ (sl ≤ Real.sin p ∧ Real.sin p ≤ sh) := by
  obtain ⟨hc, hs⟩ := cs_taylor p h0 h1
  obtain ⟨a1, a2, a3, a4⟩ := h
  have c := abs_le.1 hc
  have s := abs_le.1 hs
  exact ⟨⟨by linarith [c.1], by linarith [c.2]⟩, by linarith [s.1], by linarith [s.2]⟩

theorem dtrig (x c w : ℝ) {lo hi : ℝ} (hw : 0 ≤ w ∧ w ≤ 1 ∧ c - w ≤ lo ∧ hi ≤ c + w)
    (hx : lo ≤ x ∧ x ≤ hi) :
    (1 - w^2/2 ≤ Real.cos (x - c) ∧ Real.cos (x - c) ≤ 1) ∧ (-w ≤ Real.sin (x - c) ∧ Real.sin (x - c) ≤ w) := by
  obtain ⟨hw0, hw1, hl, hh⟩ := hw
  have hp := Real.pi_gt_three
  have d1 : -w ≤ x - c := by linarith [hx.1]
  have d2 : x - c ≤ w := by linarith [hx.2]
  have hsq : (x - c)^2 ≤ w^2 := by nlinarith
  refine ⟨⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := x - c)], Real.cos_le_one _⟩, ?_⟩
  rcases le_total 0 (x - c) with h | h
  · have := Real.sin_le h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    constructor <;> linarith
  · have e1 := Real.sin_le (show 0 ≤ -(x - c) by linarith)
    have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(x - c) by linarith) (by linarith)
    rw [Real.sin_neg] at e1 e2
    constructor <;> linarith

theorem cos_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ∧
         Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  have e := Real.cos_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sin_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ∧
         Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.sin x ∧ Real.sin x ≤ hi := by
  have e := Real.sin_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sq_lo_pos {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdl : d ≤ lo) : d^2 ≤ x^2 :=
  pow_le_pow_left₀ hd (le_trans hdl h.1) 2
theorem sq_lo_neg {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdh : hi ≤ -d) : d^2 ≤ x^2 := by
  have := pow_le_pow_left₀ hd (show d ≤ -x by linarith [h.2]) 2
  rwa [neg_sq] at this
theorem sq_lo_zero {x : ℝ} : (0:ℝ)^2 ≤ x^2 := by nlinarith [sq_nonneg x]

theorem crit_of_bounds (N : ℕ) (σ t a b t1 r1 dR dI : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b)
    (hb : b ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ t1) (hr : (N:ℝ)^(-σ) ≤ r1)
    (hR : dR^2 ≤ PRe N σ t ^ 2) (hI : dI^2 ≤ PIm N σ t ^ 2)
    (hnum : r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) < a^2*(dR^2+dI^2)) : critN N σ t := by
  unfold critN
  have hr0 : 0 ≤ (N:ℝ)^(-σ) := by positivity
  have hrr : ((N:ℝ)^(-σ))^2 ≤ r1^2 := pow_le_pow_left₀ hr0 hr 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht ht1 2
  have hs3 : (σ-1)^2 ≤ (1-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)]
  have hA : (σ^2+t^2)*((σ-1)^2+t^2) ≤ (b^2+t1^2)*((1-a)^2+t1^2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 ≤ r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) := by
    calc _ ≤ ((b^2+t1^2)*((1-a)^2+t1^2)) * r1^2 := mul_le_mul hA hrr (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : a^2 ≤ σ^2 := pow_le_pow_left₀ ha.le h1 2
  have hR2 : a^2*(dR^2+dI^2) ≤ σ^2*(PRe N σ t^2 + PIm N σ t^2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring


namespace RB_T070
open EM

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb5 : (1609437912433167/1000000000000000) ≤ Real.log (((5:ℕ)):ℝ) ∧ Real.log (((5:ℕ)):ℝ) ≤ (160943791243499/100000000000000) :=
  log_next 4 (by norm_num) 40 (693147180559479/500000000000000) (69314718056039/50000000000000) (1609437912433167/1000000000000000) (160943791243499/100000000000000) logb4.1 logb4.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((1249427243/1250000000) ≤ Real.cos (31/1024) ∧ Real.cos (31/1024) ≤ (1999083589/2000000000)) ∧ ((60537627/2000000000) ≤ Real.sin (31/1024) ∧ Real.sin (31/1024) ≤ (37836017/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp3 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp4 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt5 : ((4979393347/5000000000) ≤ Real.cos (93/1024) ∧ Real.cos (93/1024) ≤ (1991757339/2000000000)) ∧ ((906955113/10000000000) ≤ Real.sin (93/1024) ∧ Real.sin (93/1024) ≤ (453477557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt6 : ((4990837989/5000000000) ≤ Real.cos (31/512) ∧ Real.cos (31/512) ≤ (9981675979/10000000000)) ∧ ((151274721/2500000000) ≤ Real.sin (31/512) ∧ Real.sin (31/512) ≤ (121019777/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4942460491/5000000000) ≤ Real.cos (311/2048) ∧ Real.cos (311/2048) ≤ (9884920983/10000000000)) ∧ ((37818127/250000000) ≤ Real.sin (311/2048) ∧ Real.sin (311/2048) ≤ (1512725081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((9806061497/10000000000) ≤ Real.cos (101/512) ∧ Real.cos (101/512) ≤ (4903030749/5000000000)) ∧ ((979943609/5000000000) ≤ Real.sin (101/512) ∧ Real.sin (101/512) ≤ (1959887219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((1948448969/2000000000) ≤ Real.cos (233/1024) ∧ Real.cos (233/1024) ≤ (4871122423/5000000000)) ∧ ((1127903517/5000000000) ≤ Real.sin (233/1024) ∧ Real.sin (233/1024) ≤ (451161407/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((4678864597/5000000000) ≤ Real.cos (369/1024) ∧ Real.cos (369/1024) ≤ (1871545839/2000000000)) ∧ ((3526032377/10000000000) ≤ Real.sin (369/1024) ∧ Real.sin (369/1024) ≤ (1763016189/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4887636503/5000000000) ≤ Real.cos (435/2048) ∧ Real.cos (435/2048) ≤ (9775273007/10000000000)) ∧ ((16864709/80000000) ≤ Real.sin (435/2048) ∧ Real.sin (435/2048) ≤ (1054044313/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((9834603263/10000000000) ≤ Real.cos (373/2048) ∧ Real.cos (373/2048) ≤ (38416419/39062500)) ∧ ((1811236771/10000000000) ≤ Real.sin (373/2048) ∧ Real.sin (373/2048) ≤ (452809193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((2481692767/2500000000) ≤ Real.cos (31/256) ∧ Real.cos (31/256) ≤ (9926771069/10000000000)) ∧ ((1207980199/10000000000) ≤ Real.sin (31/256) ∧ Real.sin (31/256) ≤ (6039901/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp18 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt20 : ((2417375073/2500000000) ≤ Real.cos (33/128) ∧ Real.cos (33/128) ≤ (9669500293/10000000000)) ∧ ((637414901/2500000000) ≤ Real.sin (33/128) ∧ Real.sin (33/128) ≤ (509931921/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((183528331/200000000) ≤ Real.cos (837/2048) ∧ Real.cos (837/2048) ≤ (9176416551/10000000000)) ∧ ((993522121/2500000000) ≤ Real.sin (837/2048) ∧ Real.sin (837/2048) ≤ (794817697/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((4793947251/5000000000) ≤ Real.cos (295/1024) ∧ Real.cos (295/1024) ≤ (9587894503/10000000000)) ∧ ((2841175637/10000000000) ≤ Real.sin (295/1024) ∧ Real.sin (295/1024) ≤ (1420587819/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((359032753/400000000) ≤ Real.cos (935/2048) ∧ Real.cos (935/2048) ≤ (4487909413/5000000000)) ∧ ((1102119447/2500000000) ≤ Real.sin (935/2048) ∧ Real.sin (935/2048) ≤ (4408477789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp26 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((9629800567/10000000000) ≤ Real.cos (559/2048) ∧ Real.cos (559/2048) ≤ (1203725071/1250000000)) ∧ ((2695726437/10000000000) ≤ Real.sin (559/2048) ∧ Real.sin (559/2048) ≤ (1347863219/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((9497502261/10000000000) ≤ Real.cos (163/512) ∧ Real.cos (163/512) ≤ (4748751131/5000000000)) ∧ ((1565043993/5000000000) ≤ Real.sin (163/512) ∧ Real.sin (163/512) ≤ (3130087987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((4376155823/5000000000) ≤ Real.cos (517/1024) ∧ Real.cos (517/1024) ≤ (8752311647/10000000000)) ∧ ((2418524387/5000000000) ≤ Real.sin (517/1024) ∧ Real.sin (517/1024) ≤ (193481951/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((9398406403/10000000000) ≤ Real.cos (357/1024) ∧ Real.cos (357/1024) ≤ (2349601601/2500000000)) ∧ ((3416131887/10000000000) ≤ Real.sin (357/1024) ∧ Real.sin (357/1024) ≤ (213508243/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((4255460569/5000000000) ≤ Real.cos (283/512) ∧ Real.cos (283/512) ≤ (8510921139/10000000000)) ∧ ((5250163937/10000000000) ≤ Real.sin (283/512) ∧ Real.sin (283/512) ≤ (2625081969/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((4724518397/5000000000) ≤ Real.cos (683/2048) ∧ Real.cos (683/2048) ≤ (1889807359/2000000000)) ∧ ((163674247/500000000) ≤ Real.sin (683/2048) ∧ Real.sin (683/2048) ≤ (3273484941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1726817507/2000000000) ≤ Real.cos (1083/2048) ∧ Real.cos (1083/2048) ≤ (539630471/625000000)) ∧ ((5045050289/10000000000) ≤ Real.sin (1083/2048) ∧ Real.sin (1083/2048) ≤ (504505029/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4645348871/5000000000) ≤ Real.cos (97/256) ∧ Real.cos (97/256) ≤ (9290697743/10000000000)) ∧ ((462380651/1250000000) ≤ Real.sin (97/256) ∧ Real.sin (97/256) ≤ (3699045209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((206251157/250000000) ≤ Real.cos (615/1024) ∧ Real.cos (615/1024) ≤ (8250046281/10000000000)) ∧ ((1130251943/2000000000) ≤ Real.sin (615/1024) ∧ Real.sin (615/1024) ≤ (1412814929/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((7260055919/10000000000) ≤ Real.cos (1553/2048) ∧ Real.cos (1553/2048) ≤ (90750699/125000000)) ∧ ((6876887961/10000000000) ≤ Real.sin (1553/2048) ∧ Real.sin (1553/2048) ≤ (3438443981/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((9203368553/10000000000) ≤ Real.cos (823/2048) ∧ Real.cos (823/2048) ≤ (4601684277/5000000000)) ∧ ((977816677/2500000000) ≤ Real.sin (823/2048) ∧ Real.sin (823/2048) ≤ (3911266709/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((8040509839/10000000000) ≤ Real.cos (163/256) ∧ Real.cos (163/256) ≤ (100506373/125000000)) ∧ ((743200443/1250000000) ≤ Real.sin (163/256) ∧ Real.sin (163/256) ≤ (1189120709/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((9143112751/10000000000) ≤ Real.cos (427/1024) ∧ Real.cos (427/1024) ≤ (571444547/625000000)) ∧ ((4050122123/10000000000) ≤ Real.sin (427/1024) ∧ Real.sin (427/1024) ≤ (1012530531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((493498059/625000000) ≤ Real.cos (1353/2048) ∧ Real.cos (1353/2048) ≤ (1579193789/2000000000)) ∧ ((383516187/625000000) ≤ Real.sin (1353/2048) ∧ Real.sin (1353/2048) ≤ (6136258993/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((1146809373/1250000000) ≤ Real.cos (419/1024) ∧ Real.cos (419/1024) ≤ (1834894997/2000000000)) ∧ ((1989284341/5000000000) ≤ Real.sin (419/1024) ∧ Real.sin (419/1024) ≤ (3978568683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((497958401/625000000) ≤ Real.cos (1329/2048) ∧ Real.cos (1329/2048) ≤ (7967334417/10000000000)) ∧ ((1208661777/2000000000) ≤ Real.sin (1329/2048) ∧ Real.sin (1329/2048) ≤ (3021654443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((2270190529/2500000000) ≤ Real.cos (885/2048) ∧ Real.cos (885/2048) ≤ (9080762117/10000000000)) ∧ ((4188049591/10000000000) ≤ Real.sin (885/2048) ∧ Real.sin (885/2048) ≤ (523506199/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((6492048123/10000000000) ≤ Real.cos (885/1024) ∧ Real.cos (885/1024) ≤ (1623012031/2500000000)) ∧ ((3803068207/5000000000) ≤ Real.sin (885/1024) ∧ Real.sin (885/1024) ≤ (1521227283/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((1803266187/2000000000) ≤ Real.cos (229/512) ∧ Real.cos (229/512) ≤ (1127041367/1250000000)) ∧ ((432501751/1000000000) ≤ Real.sin (229/512) ∧ Real.sin (229/512) ≤ (4325017511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((3795117517/5000000000) ≤ Real.cos (363/512) ∧ Real.cos (363/512) ≤ (1518047007/2000000000)) ∧ ((1627658059/2500000000) ≤ Real.sin (363/512) ∧ Real.sin (363/512) ≤ (6510632237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((3129422353/5000000000) ≤ Real.cos (229/256) ∧ Real.cos (229/256) ≤ (6258844707/10000000000)) ∧ ((1559831567/2000000000) ≤ Real.sin (229/256) ∧ Real.sin (229/256) ≤ (1949789459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((904776619/1000000000) ≤ Real.cos (901/2048) ∧ Real.cos (901/2048) ≤ (9047766191/10000000000)) ∧ ((851772903/2000000000) ≤ Real.sin (901/2048) ∧ Real.sin (901/2048) ≤ (1064716129/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((8949833969/10000000000) ≤ Real.cos (947/2048) ∧ Real.cos (947/2048) ≤ (894983397/1000000000)) ∧ ((4460994499/10000000000) ≤ Real.sin (947/2048) ∧ Real.sin (947/2048) ≤ (8921989/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((1858076387/2500000000) ≤ Real.cos (1501/2048) ∧ Real.cos (1501/2048) ≤ (7432305549/10000000000)) ∧ ((334517691/500000000) ≤ Real.sin (1501/2048) ∧ Real.sin (1501/2048) ≤ (6690353821/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((1203981123/2000000000) ≤ Real.cos (947/1024) ∧ Real.cos (947/1024) ≤ (376244101/625000000)) ∧ ((7985032021/10000000000) ≤ Real.sin (947/1024) ∧ Real.sin (947/1024) ≤ (3992516011/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((4440643227/5000000000) ≤ Real.cos (489/1024) ∧ Real.cos (489/1024) ≤ (1776257291/2000000000)) ∧ ((4595949403/10000000000) ≤ Real.sin (489/1024) ∧ Real.sin (489/1024) ≤ (1148987351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((7270121693/10000000000) ≤ Real.cos (775/1024) ∧ Real.cos (775/1024) ≤ (3635060847/5000000000)) ∧ ((343312287/500000000) ≤ Real.sin (775/1024) ∧ Real.sin (775/1024) ≤ (6866245741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((1155089963/2000000000) ≤ Real.cos (489/512) ∧ Real.cos (489/512) ≤ (721931227/1250000000)) ∧ ((2040897159/2500000000) ≤ Real.sin (489/512) ∧ Real.sin (489/512) ≤ (8163588637/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((891316811/2000000000) ≤ Real.cos (2271/2048) ∧ Real.cos (2271/2048) ≤ (557073007/1250000000)) ∧ ((8952030973/10000000000) ≤ Real.sin (2271/2048) ∧ Real.sin (2271/2048) ≤ (4476015487/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4457354839/5000000000) ≤ Real.cos (963/2048) ∧ Real.cos (963/2048) ≤ (8914709679/10000000000)) ∧ ((4530778227/10000000000) ≤ Real.sin (963/2048) ∧ Real.sin (963/2048) ≤ (1132694557/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((294003379/400000000) ≤ Real.cos (763/1024) ∧ Real.cos (763/1024) ≤ (1837521119/2500000000)) ∧ ((6780579489/10000000000) ≤ Real.sin (763/1024) ∧ Real.sin (763/1024) ≤ (678057949/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((2949176709/5000000000) ≤ Real.cos (1925/2048) ∧ Real.cos (1925/2048) ≤ (5898353419/10000000000)) ∧ ((8075235411/10000000000) ≤ Real.sin (1925/2048) ∧ Real.sin (1925/2048) ≤ (2018808853/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((184672883/200000000) ≤ Real.cos (807/2048) ∧ Real.cos (807/2048) ≤ (9233644151/10000000000)) ∧ ((3839246761/10000000000) ≤ Real.sin (807/2048) ∧ Real.sin (807/2048) ≤ (1919623381/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 11 16 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 10 16 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 12 16 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 11 16 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((2245566731/2500000000) ≤ Real.cos (233/512) ∧ Real.cos (233/512) ≤ (359290677/400000000)) ∧ ((4395324891/10000000000) ≤ Real.sin (233/512) ∧ Real.sin (233/512) ≤ (1098831223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((7510196007/10000000000) ≤ Real.cos (1477/2048) ∧ Real.cos (1477/2048) ≤ (938774501/1250000000)) ∧ ((3301399549/5000000000) ≤ Real.sin (1477/2048) ∧ Real.sin (1477/2048) ≤ (6602799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 11 16 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 10 16 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((9543791699/10000000000) ≤ Real.cos (621/2048) ∧ Real.cos (621/2048) ≤ (95437917/100000000)) ∧ ((1492986939/5000000000) ≤ Real.sin (621/2048) ∧ Real.sin (621/2048) ≤ (2985973879/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((9113203799/10000000000) ≤ Real.cos (869/2048) ∧ Real.cos (869/2048) ≤ (45566019/50000000)) ∧ ((82339581/200000000) ≤ Real.sin (869/2048) ∧ Real.sin (869/2048) ≤ (4116979051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-((7/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (7/8) 7 8 (9147839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 6 8 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (0) ≤ t) (h4 : t ≤ (7/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (7/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (-109/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63597/1048576) := imul_nn (-109/1048576) (63597/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (31/1024) (31853/1048576) (by norm_num) hx2
  have hc2 : (4990805627/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (500230641/500000000) := cos_encl2 _ (31/1024) (isub (4990805627/5000000000) (500230641/500000000) (imul_nn (9990806129/10000000000) (1999083589/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-73559/80000000) (73559/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-543107/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (303161413/5000000000) := sin_encl2 _ (31/1024) (iadd (-543107/5000000000) (303161413/5000000000) (imul_nn (75637119/2500000000) (37836017/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-30363469/1000000000) (30363469/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6758824469/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7074331237/10000000000) := imul_nn (6758824469/10000000000) (7074331237/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-76807/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (428735083/10000000000) := imul_px (-76807/1000000000) (428735083/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16758824469/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17074331237/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-76807/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (428735083/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-8537165619/10000000000) (-1466397141/2000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-67207/10000000000) (468929/125000000) hT hI2 (by norm_num)
  have e3 := icmul (6758824469/5000000000) (7074331237/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (311276007/625000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6854191089/10000000000) := iadd (311276007/625000000) (6854191089/10000000000) (iadd (-4268616413/5000000000) (-1458894277/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (93375249/625000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-107183771/5000000000) (76807/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (-76807/500000000) (428735083/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-857854201/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (854953833/5000000000) := isub (-857854201/10000000000) (854953833/5000000000) (isub (-76807/2000000000) (854185763/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (311276007/625000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (7/80) (5931643/8388608) (311276007/625000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (0) ≤ t) (h4 : t ≤ (7/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (7/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (-109/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63597/1048576) := imul_nn (-109/1048576) (63597/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (31/1024) (31853/1048576) (by norm_num) hx2
  have hc2 : (4990805627/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (500230641/500000000) := cos_encl2 _ (31/1024) (isub (4990805627/5000000000) (500230641/500000000) (imul_nn (9990806129/10000000000) (1999083589/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-73559/80000000) (73559/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-543107/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (303161413/5000000000) := sin_encl2 _ (31/1024) (iadd (-543107/5000000000) (303161413/5000000000) (imul_nn (75637119/2500000000) (37836017/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-30363469/1000000000) (30363469/1000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3236136281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6774402447/10000000000) := imul_nn (3236136281/5000000000) (6774402447/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-367753/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (410558101/10000000000) := imul_px (-367753/5000000000) (410558101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8236136281/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16774402447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-367753/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (410558101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7338801071/10000000000) (-617710221/1000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-64357/10000000000) (17961917/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (3236136281/2500000000) (6774402447/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (350354981/625000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3703813259/5000000000) := iadd (350354981/625000000) (3703813259/5000000000) (iadd (-1834716357/2500000000) (-767647297/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (293552043/2000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-17961917/1000000000) (40223/1250000000) hM hI2 (by norm_num)
  have f3 := icmul (-367753/2500000000) (410558101/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-410718993/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1648850397/10000000000) := isub (-410718993/5000000000) (1648850397/10000000000) (isub (-40223/1250000000) (329475877/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (350354981/625000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (7/80) (11360321/16777216) (350354981/625000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/80) ≤ t) (h4 : t ≤ (7/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/80) ≤ t ∧ t ≤ (7/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (31635/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63597/524288) := imul_nn (31635/524288) (63597/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (93/1024) (15981/524288) (by norm_num) hx2
  have hc2 : (9926515073/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9986431901/10000000000) := cos_encl2 _ (93/1024) (isub (9926515073/10000000000) (9986431901/10000000000) (imul_nn (9954160279/10000000000) (1991757339/2000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-13822603/5000000000) (13822603/5000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (75372079/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1210512263/10000000000) := sin_encl2 _ (93/1024) (iadd (75372079/1250000000) (1210512263/10000000000) (imul_nn (906533781/10000000000) (453477557/5000000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-303557149/10000000000) (303557149/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1680379331/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3530737691/5000000000) := imul_nn (1680379331/2500000000) (3530737691/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (408292119/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (26748801/312500000) := imul_nn (408292119/10000000000) (26748801/312500000) hp2 hs2 (by norm_num)
  have hS2 : (4180379331/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8530737691/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (408292119/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (26748801/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-8530737691/10000000000) (-7315663829/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (893139/250000000) (74896643/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (1680379331/1250000000) (3530737691/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (4948022517/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6957080221/10000000000) := iadd (4948022517/10000000000) (6957080221/10000000000) (iadd (-8495012131/10000000000) (-7165870543/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (292626553/2000000000) (186609887/625000000) hT hS2 (by norm_num)
  have f2 := imul_py (-26748801/625000000) (-89313901/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (408292119/5000000000) (26748801/156250000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-70162697/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (259715477/1000000000) := isub (-70162697/10000000000) (259715477/1000000000) (isub (1641760567/10000000000) (6667459/19531250) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4948022517/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (1/2) (9/16) (7/40) (5931643/8388608) (4948022517/10000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/80) ≤ t) (h4 : t ≤ (7/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/80) ≤ t ∧ t ≤ (7/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (31635/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63597/524288) := imul_nn (31635/524288) (63597/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (93/1024) (15981/524288) (by norm_num) hx2
  have hc2 : (9926515073/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9986431901/10000000000) := cos_encl2 _ (93/1024) (isub (9926515073/10000000000) (9986431901/10000000000) (imul_nn (9954160279/10000000000) (1991757339/2000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-13822603/5000000000) (13822603/5000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (75372079/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1210512263/10000000000) := sin_encl2 _ (93/1024) (iadd (75372079/1250000000) (1210512263/10000000000) (imul_nn (906533781/10000000000) (453477557/5000000000) pt5.2 hd2.1 (by norm_num)) (imul_px (-303557149/10000000000) (303557149/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6436547117/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (169052291/250000000) := imul_nn (6436547117/10000000000) (169052291/250000000) hp2 hc2 (by norm_num)
  have hi2 : (390981877/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (102458953/1250000000) := imul_nn (390981877/10000000000) (102458953/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (16436547117/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (419052291/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (390981877/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (102458953/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7333415093/10000000000) (-385231573/625000000) hM hS2 (by norm_num)
  have e2 := imul_nn (17105457/5000000000) (28688507/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (6436547117/5000000000) (169052291/125000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1114778011/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7503920647/10000000000) := iadd (1114778011/2000000000) (7503920647/10000000000) (iadd (-7299204179/10000000000) (-6020262633/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (89887367/625000000) (2933366037/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-700403/19531250) (-146618203/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (390981877/5000000000) (102458953/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-54527173/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2510008619/10000000000) := isub (-54527173/10000000000) (2510008619/10000000000) (isub (63392643/400000000) (3291972373/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1114778011/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (9/16) (5/8) (7/40) (11360321/16777216) (1114778011/2000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (0) ≤ t) (h4 : t ≤ (7/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (7/40) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (-109/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63597/524288) := imul_nn (-109/524288) (63597/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (31/512) (31853/524288) (by norm_num) hx2
  have hc2 : (4963245717/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (10018438627/10000000000) := cos_encl2 _ (31/512) (isub (4963245717/5000000000) (10018438627/10000000000) (imul_nn (4981627041/5000000000) (9981675979/10000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-4595331/1250000000) (4595331/1250000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2452359/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (605766687/5000000000) := sin_encl2 _ (31/512) (iadd (-2452359/10000000000) (605766687/5000000000) (imul_nn (60398213/1000000000) (121019777/2000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-606434489/10000000000) (606434489/10000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1475581437/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (324807757/500000000) := imul_nn (1475581437/2500000000) (324807757/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1590159/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (78558237/1000000000) := imul_px (-1590159/10000000000) (78558237/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3975581437/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (824807757/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1590159/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (78558237/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3093029089/5000000000) (-3975581437/10000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-139139/5000000000) (27495383/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (1475581437/1250000000) (324807757/250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (35114469/62500000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4577102879/5000000000) := iadd (35114469/62500000) (4577102879/5000000000) (iadd (-773292057/1250000000) (-1919052261/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (57736543/200000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-294593389/10000000000) (59631/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1590159/5000000000) (78558237/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-31435221/200000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3184600857/10000000000) := isub (-31435221/200000000) (3184600857/10000000000) (isub (-59631/1000000000) (3181420539/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (35114469/62500000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (7/40) (10878681/16777216) (35114469/62500000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/40) ≤ t) (h4 : t ≤ (21/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/40) ≤ t ∧ t ≤ (21/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (127193/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (191271/1048576) := imul_nn (127193/1048576) (191271/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (311/2048) (32039/1048576) (by norm_num) hx2
  have hc2 : (15365759/15625000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9931141953/10000000000) := cos_encl2 _ (311/2048) (isub (15365759/15625000) (9931141953/10000000000) (imul_nn (988030673/1000000000) (9884920983/10000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-4622097/1000000000) (4622097/1000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (604993721/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1814756583/10000000000) := sin_encl2 _ (311/2048) (iadd (604993721/5000000000) (1814756583/10000000000) (imul_nn (1476581/9765625) (1512725081/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-151015751/5000000000) (151015751/5000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3329465443/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1755594869/2500000000) := imul_nn (3329465443/5000000000) (1755594869/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (204828973/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1283226989/10000000000) := imul_nn (204828973/2500000000) (1283226989/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8329465443/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4255594869/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (204828973/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1283226989/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-4255594869/5000000000) (-3644141131/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (143380281/10000000000) (67369417/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (3329465443/2500000000) (1755594869/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (990010463/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (283732951/400000000) := iadd (990010463/2000000000) (283732951/400000000) (iadd (-8367809457/10000000000) (-6951435177/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (583062581/2000000000) (4468374613/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-128322699/2000000000) (-179225351/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (204828973/1250000000) (1283226989/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (707309629/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (867839081/2500000000) := isub (707309629/10000000000) (867839081/2500000000) (isub (3273763607/10000000000) (1277497027/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (990010463/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (707309629/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (1/2) (9/16) (21/80) (5931643/8388608) (990010463/2000000000) (707309629/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/40) ≤ t) (h4 : t ≤ (21/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/40) ≤ t ∧ t ≤ (21/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (127193/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (191271/1048576) := imul_nn (127193/1048576) (191271/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (311/2048) (32039/1048576) (by norm_num) hx2
  have hc2 : (15365759/15625000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9931141953/10000000000) := cos_encl2 _ (311/2048) (isub (15365759/15625000) (9931141953/10000000000) (imul_nn (988030673/1000000000) (9884920983/10000000000) pt9.1 hd2.1 (by norm_num)) (imul_px (-4622097/1000000000) (4622097/1000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (604993721/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1814756583/10000000000) := sin_encl2 _ (311/2048) (iadd (604993721/5000000000) (1814756583/10000000000) (imul_nn (1476581/9765625) (1512725081/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_px (-151015751/5000000000) (151015751/5000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6376614137/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6724653273/10000000000) := imul_nn (6376614137/10000000000) (6724653273/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (156915919/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (122882231/1000000000) := imul_nn (156915919/2000000000) (122882231/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (16376614137/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16724653273/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (156915919/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (122882231/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7317035807/10000000000) (-6141230301/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (137301429/10000000000) (322565857/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (6376614137/5000000000) (6724653273/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (696686737/1250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3815321051/5000000000) := iadd (696686737/1250000000) (3815321051/5000000000) (iadd (-3589867189/5000000000) (-1454666111/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2865907473/10000000000) (878044297/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-537609761/10000000000) (-73554337/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (156915919/1000000000) (122882231/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (702480201/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (419834007/1250000000) := isub (702480201/10000000000) (419834007/1250000000) (isub (3160124821/10000000000) (2463915623/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (696686737/1250000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (702480201/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (21/80) (11360321/16777216) (696686737/1250000000) (702480201/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/80) ≤ t) (h4 : t ≤ (49/160)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/80) ≤ t ∧ t ≤ (49/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (190789/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (222907/1048576) := imul_nn (190789/1048576) (222907/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (101/512) (16059/1048576) (by norm_num) hx2
  have hc2 : (9774895703/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9836077281/10000000000) := cos_encl2 _ (101/512) (isub (9774895703/10000000000) (9836077281/10000000000) (imul_nn (4902455743/5000000000) (4903030749/5000000000) pt10.1 hd2.1 (by norm_num)) (imul_px (-30015783/10000000000) (30015783/10000000000) pt10.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1809476991/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2110067599/10000000000) := sin_encl2 _ (101/512) (iadd (1809476991/10000000000) (2110067599/10000000000) (imul_nn (1959657371/10000000000) (1959887219/10000000000) pt10.2 hd2.1 (by norm_num)) (imul_px (-7509019/500000000) (7509019/500000000) pt10.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (413678229/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3477579293/5000000000) := imul_nn (413678229/625000000) (3477579293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1225246811/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (74602173/500000000) := imul_nn (1225246811/10000000000) (74602173/500000000) hp2 hs2 (by norm_num)
  have hS2 : (1038678229/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8477579293/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1225246811/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (74602173/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-8477579293/10000000000) (-7270747603/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (321627287/10000000000) (45693831/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (413678229/312500000) (3477579293/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2540875661/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7096507879/10000000000) := iadd (2540875661/5000000000) (7096507879/10000000000) (iadd (-4077976003/5000000000) (-6813809293/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4362448561/10000000000) (5192517317/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-74602173/1000000000) (-536045479/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (1225246811/5000000000) (74602173/250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (23930089/125000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (139521817/400000000) := isub (23930089/125000000) (139521817/400000000) (isub (122462351/250000000) (5938539047/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2540875661/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (23930089/125000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (1/2) (9/16) (49/160) (5931643/8388608) (2540875661/5000000000) (23930089/125000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (49/160) ≤ t) (h4 : t ≤ (7/20)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/160) ≤ t ∧ t ≤ (7/20) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (222587/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254597/1048576) := imul_nn (222587/1048576) (254597/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (233/1024) (16005/1048576) (by norm_num) hx2
  have hc2 : (2426669587/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9776676487/10000000000) := cos_encl2 _ (233/1024) (isub (2426669587/2500000000) (9776676487/10000000000) (imul_nn (9741109989/10000000000) (4871122423/5000000000) pt11.1 hd2.1 (by norm_num)) (imul_px (-34431641/10000000000) (34431641/10000000000) pt11.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (421368589/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2404508349/10000000000) := sin_encl2 _ (233/1024) (iadd (421368589/2000000000) (2404508349/10000000000) (imul_nn (2255544259/10000000000) (451161407/2000000000) pt11.2 hd2.1 (by norm_num)) (imul_px (-74350657/5000000000) (74350657/5000000000) pt11.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (657265981/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (216036121/312500000) := imul_nn (657265981/1000000000) (216036121/312500000) hp2 hc2 (by norm_num)
  have hi2 : (713300753/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (21253057/125000000) := imul_nn (713300753/5000000000) (21253057/125000000) hp2 hs2 (by norm_num)
  have hS2 : (1657265981/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (528536121/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (713300753/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (21253057/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp13 rp14 h1 h2
  have hx3 : (352519/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403193/1048576) := imul_nn (352519/1048576) (403193/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (369/1024) (25337/1048576) (by norm_num) hx3
  have hc3 : (9269796991/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (590183099/625000000) := cos_encl2 _ (369/1024) (isub (9269796991/10000000000) (590183099/625000000) (imul_nn (467749869/500000000) (1871545839/2000000000) pt12.1 hd3.1 (by norm_num)) (imul_px (-85200389/10000000000) (85200389/10000000000) pt12.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (206180619/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (938036373/2500000000) := sin_encl2 _ (369/1024) (iadd (206180619/625000000) (938036373/2500000000) (imul_nn (1762501509/5000000000) (1763016189/5000000000) pt12.2 hd3.1 (by norm_num)) (imul_px (-113056557/5000000000) (113056557/5000000000) pt12.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4996770643/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (681484941/1250000000) := imul_nn (4996770643/10000000000) (681484941/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1778226237/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1083151421/5000000000) := imul_nn (1778226237/10000000000) (1083151421/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (21569430453/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (111825177/50000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3204827743/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1933273701/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-111825177/100000000) (-9436625823/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (30671203/312500000) (1353291591/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (14990311929/10000000000) (2044454823/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (191570909/400000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (258509511/312500000) := iadd (191570909/400000000) (258509511/312500000) (iadd (-2550259801/2500000000) (-1010416779/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1651409519/2500000000) (782776239/1000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1933273701/10000000000) (-1402112137/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (5334678711/10000000000) (3249454263/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1508841687/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (221317869/500000000) := isub (1508841687/10000000000) (221317869/500000000) (isub (8007750213/10000000000) (9761036091/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (191570909/400000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1508841687/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (7/20) (9686333/16777216) (191570909/400000000) (1508841687/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/80) ≤ t) (h4 : t ≤ (7/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/80) ≤ t ∧ t ≤ (7/20) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (190789/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254651/1048576) := imul_nn (190789/1048576) (254651/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (435/2048) (31931/1048576) (by norm_num) hx2
  have hc2 : (1213318201/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9839468047/10000000000) := cos_encl2 _ (435/2048) (isub (1213318201/1250000000) (9839468047/10000000000) (imul_nn (1221342581/1250000000) (9775273007/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-401219/62500000) (401219/62500000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1809436787/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2405763037/10000000000) := sin_encl2 _ (435/2048) (iadd (1809436787/10000000000) (2405763037/10000000000) (imul_nn (1053555599/5000000000) (1054044313/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-297674411/10000000000) (297674411/10000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6293914601/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3331289157/5000000000) := imul_nn (6293914601/10000000000) (3331289157/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1173274311/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (407252317/2500000000) := imul_nn (1173274311/10000000000) (407252317/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (16293914601/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8331289157/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1173274311/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (407252317/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7289878013/10000000000) (-244408719/400000000) hM hS2 (by norm_num)
  have e2 := imul_nn (153992253/5000000000) (142538311/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (6293914601/5000000000) (3331289157/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1121187139/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7785091897/10000000000) := iadd (1121187139/2000000000) (7785091897/10000000000) (iadd (-6981893507/10000000000) (-5540064731/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2138576291/5000000000) (583190241/1000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-142538311/2000000000) (-219988933/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (1173274311/5000000000) (407252317/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (182388989/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (4198045343/10000000000) := isub (182388989/1250000000) (4198045343/10000000000) (isub (294820653/625000000) (1308918793/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1121187139/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (182388989/1250000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (7/20) (11360321/16777216) (1121187139/2000000000) (182388989/1250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx10 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/40) ≤ t) (h4 : t ≤ (7/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/40) ≤ t ∧ t ≤ (7/20) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (127193/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254759/1048576) := imul_nn (127193/1048576) (254759/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (373/2048) (63783/1048576) (by norm_num) hx2
  have hc2 : (606639663/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9944777553/10000000000) := cos_encl2 _ (373/2048) (isub (606639663/625000000) (9944777553/10000000000) (imul_nn (9816408897/10000000000) (38416419/39062500) pt16.1 hd2.1 (by norm_num)) (imul_px (-110174289/10000000000) (110174289/10000000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (241932923/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (96378323/400000000) := sin_encl2 _ (373/2048) (iadd (241932923/2000000000) (96378323/400000000) (imul_nn (903942959/5000000000) (452809193/2500000000) pt16.2 hd2.1 (by norm_num)) (imul_px (-598221303/10000000000) (598221303/10000000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2885680143/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (806048979/1250000000) := imul_nn (2885680143/5000000000) (806048979/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (179817679/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (312468121/2000000000) := imul_nn (179817679/2500000000) (312468121/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7885680143/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2056048979/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (179817679/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (312468121/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-6168146937/10000000000) (-3942840071/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1006979/80000000) (136704803/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (2885680143/2500000000) (806048979/625000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (550044601/1000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1900152561/2000000000) := iadd (550044601/1000000000) (1900152561/2000000000) (iadd (-3021137281/5000000000) (-3396020859/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (55199761/200000000) (2878468571/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-585877727/10000000000) (-179817679/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (179817679/1250000000) (312468121/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-184875481/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (4904273437/10000000000) := isub (-184875481/10000000000) (4904273437/10000000000) (isub (2939805729/10000000000) (6342814869/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (550044601/1000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (5/8) (3/4) (7/20) (10878681/16777216) (550044601/1000000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx11 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (7/20)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (0) ≤ t ∧ t ≤ (7/20) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (-435/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (254387/1048576) := imul_nn (-435/1048576) (254387/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (31/256) (127411/1048576) (by norm_num) hx2
  have hc2 : (4853354989/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (201471021/200000000) := cos_encl2 _ (31/256) (isub (4853354989/5000000000) (201471021/200000000) (imul_nn (9853489959/10000000000) (9926771069/10000000000) pt17.1 hd2.1 (by norm_num)) (imul_px (-146779981/10000000000) (146779981/10000000000) pt17.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-1425071/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2414168239/10000000000) := sin_encl2 _ (31/256) (iadd (-1425071/2000000000) (2414168239/10000000000) (imul_nn (299765671/2500000000) (6039901/50000000) pt17.2 hd2.1 (by norm_num)) (imul_px (-1206188039/10000000000) (1206188039/10000000000) pt17.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4853353831/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2994885451/5000000000) := imul_nn (4853353831/10000000000) (2994885451/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4236763/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (143547341/1000000000) := imul_px (-4236763/10000000000) (143547341/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (14853353831/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7994885451/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4236763/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (143547341/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1998721363/5000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-370717/2500000000) (251207847/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (4853353831/5000000000) (2994885451/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1426945517/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (6240978749/5000000000) := iadd (1426945517/2500000000) (6240978749/5000000000) (iadd (-1999462797/5000000000) (251207847/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (0) (699552477/1250000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-358868353/10000000000) (1059191/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-4236763/5000000000) (143547341/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (-2872006011/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1192752339/2000000000) := isub (-2872006011/10000000000) (1192752339/2000000000) (isub (-1059191/10000000000) (5955288169/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1426945517/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_zero
  exact crit_of_bounds 2 σ t (3/4) (1) (7/20) (9975795/16777216) (1426945517/2500000000) (0) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx12 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/20) ≤ t) (h4 : t ≤ (63/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (63/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (127193/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (143143/524288) := imul_nn (127193/524288) (143143/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (33/128) (7975/524288) (by norm_num) hx2
  have hc2 : (9629598497/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4854141717/5000000000) := cos_encl2 _ (33/128) (isub (9629598497/10000000000) (4854141717/5000000000) (imul_nn (4834190819/5000000000) (9669500293/10000000000) pt20.1 hd2.1 (by norm_num)) (imul_px (-38783141/10000000000) (38783141/10000000000) pt20.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (150142553/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2696743393/10000000000) := sin_encl2 _ (33/128) (iadd (150142553/625000000) (2696743393/10000000000) (imul_nn (637341159/2500000000) (509931921/2000000000) pt20.2 hd2.1 (by norm_num)) (imul_px (-36770947/2500000000) (36770947/2500000000) pt20.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1630116729/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6864794669/10000000000) := imul_nn (1630116729/2500000000) (6864794669/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (203331333/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (190688599/1000000000) := imul_nn (203331333/1250000000) (190688599/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (4130116729/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16864794669/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (203331333/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (190688599/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp13 rp14 h1 h2
  have hx3 : (50399/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (56737/131072) := imul_nn (50399/131072) (56737/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (837/2048) (3169/131072) (by norm_num) hx3
  have hc3 : (1815530153/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (231812507/250000000) := cos_encl2 _ (837/2048) (isub (1815530153/2000000000) (231812507/250000000) (imul_nn (4586867247/5000000000) (9176416551/10000000000) pt21.1 hd3.1 (by norm_num)) (imul_px (-96083729/10000000000) (96083729/10000000000) pt21.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3751063667/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4195951767/10000000000) := sin_encl2 _ (837/2048) (iadd (3751063667/10000000000) (4195951767/10000000000) (imul_nn (3972926949/10000000000) (794817697/2000000000) pt21.2 hd3.1 (by norm_num)) (imul_px (-110931641/5000000000) (110931641/5000000000) pt21.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4893196571/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1070696419/2000000000) := imul_nn (4893196571/10000000000) (1070696419/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2021964971/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2422534589/10000000000) := imul_nn (2021964971/10000000000) (2422534589/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (21413663487/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5554569191/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (729723127/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4329420579/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-5554569191/5000000000) (-374739111/400000000) hM hS3 (by norm_num)
  have e2 := imul_nn (79813467/625000000) (1704709353/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (14679589713/10000000000) (3212089257/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (4847466803/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8396677863/10000000000) := iadd (4847466803/10000000000) (8396677863/10000000000) (iadd (-983212291/1000000000) (-3831884211/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (374739111/500000000) (2187111619/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-216471029/1000000000) (-79813467/500000000) hM hI3 (by norm_num)
  have f3 := icmul (6065894913/10000000000) (7267603767/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1823447793/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (4847261853/10000000000) := isub (1823447793/10000000000) (4847261853/10000000000) (isub (227276289/250000000) (5456578383/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (4847466803/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1823447793/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (9/16) (63/160) (9686333/16777216) (4847466803/10000000000) (1823447793/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx13 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (63/160) ≤ t) (h4 : t ≤ (7/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/160) ≤ t ∧ t ≤ (7/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (286177/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (317983/1048576) := imul_nn (286177/1048576) (317983/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (295/1024) (15903/1048576) (by norm_num) hx2
  have hc2 : (9543701743/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (75242067/78125000) := cos_encl2 _ (295/1024) (isub (9543701743/10000000000) (75242067/78125000) (imul_nn (1198348977/1250000000) (9587894503/10000000000) pt22.1 hd2.1 (by norm_num)) (imul_px (-43090073/10000000000) (43090073/10000000000) pt22.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2695436159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2986588357/10000000000) := sin_encl2 _ (295/1024) (iadd (2695436159/10000000000) (2986588357/10000000000) (imul_nn (1420424439/5000000000) (1420587819/5000000000) pt22.2 hd2.1 (by norm_num)) (imul_px (-145412719/10000000000) (145412719/10000000000) pt22.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (132076203/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6810136109/10000000000) := imul_nn (132076203/200000000) (6810136109/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (373023993/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1055918689/5000000000) := imul_nn (373023993/2000000000) (1055918689/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (332076203/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16810136109/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (373023993/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1055918689/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (453449/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (503991/1048576) := imul_nn (453449/1048576) (503991/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (935/2048) (25271/1048576) (by norm_num) hx3
  have hc3 : (4433483241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (56762903/62500000) := cos_encl2 _ (935/2048) (isub (4433483241/5000000000) (56762903/62500000) (imul_nn (1121651517/1250000000) (4487909413/5000000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-53122827/5000000000) (53122827/5000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4190877551/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4624797749/10000000000) := sin_encl2 _ (935/2048) (iadd (4190877551/10000000000) (4624797749/10000000000) (imul_nn (4407197511/10000000000) (4408477789/10000000000) pt25.2 hd3.1 (by norm_num)) (imul_px (-5407999/250000000) (5407999/250000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2473285761/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5243533903/10000000000) := imul_nn (2473285761/5000000000) (5243533903/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2337944503/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (534025801/2000000000) := imul_nn (2337944503/10000000000) (534025801/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2693797709/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5513417503/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1050766117/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4781966383/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-5513417503/5000000000) (-315679419/312500000) hM hS3 (by norm_num)
  have e2 := imul_nn (827478317/5000000000) (2092110293/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (7419857283/5000000000) (15730601709/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (2733918097/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (3860485297/5000000000) := iadd (2733918097/5000000000) (3860485297/5000000000) (iadd (-2342969593/2500000000) (-1601926223/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8485462783/10000000000) (9648480631/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-298872899/1250000000) (-1970186469/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (7013833509/10000000000) (1602077403/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2445262237/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2512815157/5000000000) := isub (2445262237/10000000000) (2512815157/5000000000) (isub (2613912313/2500000000) (12039463823/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2733918097/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2445262237/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (7/16) (9686333/16777216) (2733918097/5000000000) (2445262237/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx14 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (63/160) ≤ t) (h4 : t ≤ (7/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/160) ≤ t ∧ t ≤ (7/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (286177/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (317983/1048576) := imul_nn (286177/1048576) (317983/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (295/1024) (15903/1048576) (by norm_num) hx2
  have hc2 : (9543701743/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (75242067/78125000) := cos_encl2 _ (295/1024) (isub (9543701743/10000000000) (75242067/78125000) (imul_nn (1198348977/1250000000) (9587894503/10000000000) pt22.1 hd2.1 (by norm_num)) (imul_px (-43090073/10000000000) (43090073/10000000000) pt22.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2695436159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2986588357/10000000000) := sin_encl2 _ (295/1024) (iadd (2695436159/10000000000) (2986588357/10000000000) (imul_nn (1420424439/5000000000) (1420587819/5000000000) pt22.2 hd2.1 (by norm_num)) (imul_px (-145412719/10000000000) (145412719/10000000000) pt22.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6462303853/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1332841759/2000000000) := imul_nn (6462303853/10000000000) (1332841759/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (228144277/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (413317003/2000000000) := imul_nn (228144277/1250000000) (413317003/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (16462303853/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3332841759/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (228144277/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (413317003/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7811347873/10000000000) (-1440451587/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (89831809/1250000000) (180826189/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (6462303853/5000000000) (1332841759/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1166382861/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (35151453/50000000) := iadd (1166382861/2000000000) (35151453/50000000) (iadd (-7092693401/10000000000) (-629812699/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3241016071/5000000000) (1822647837/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-484355863/5000000000) (-798504969/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (228144277/625000000) (413317003/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3147367081/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2304497321/5000000000) := isub (3147367081/10000000000) (2304497321/5000000000) (isub (7280537111/10000000000) (4129651537/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1166382861/2000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3147367081/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (7/16) (1451135/2097152) (1166382861/2000000000) (3147367081/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx15 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/20) ≤ t) (h4 : t ≤ (7/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (7/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (127193/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (159015/524288) := imul_nn (127193/524288) (159015/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/2048) (15911/524288) (by norm_num) hx2
  have hc2 : (9543556657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (971161/1000000) := cos_encl2 _ (559/2048) (isub (9543556657/10000000000) (971161/1000000) (imul_nn (9625366089/10000000000) (1203725071/1250000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-10226179/1250000000) (10226179/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2402241573/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (746992483/2500000000) := sin_encl2 _ (559/2048) (iadd (2402241573/10000000000) (746992483/2500000000) (imul_nn (2694485067/10000000000) (1347863219/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-146121747/5000000000) (146121747/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6188229367/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6576002063/10000000000) := imul_nn (6188229367/10000000000) (6576002063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (389415141/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2023237799/10000000000) := imul_nn (389415141/2500000000) (2023237799/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16188229367/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16576002063/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (389415141/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2023237799/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7252000903/10000000000) (-1517646503/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (545181197/10000000000) (442583269/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (6188229367/5000000000) (6576002063/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1417409757/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1991646163/2500000000) := iadd (1417409757/2500000000) (1991646163/2500000000) (iadd (-3353409853/5000000000) (-2592709737/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2832940139/5000000000) (7252000903/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-442583269/5000000000) (-584122711/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (389415141/1250000000) (2023237799/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2203527391/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5021846313/10000000000) := isub (2203527391/10000000000) (5021846313/10000000000) (isub (6250002989/10000000000) (8137167441/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1417409757/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2203527391/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (9/16) (5/8) (7/16) (11360321/16777216) (1417409757/2500000000) (2203527391/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx16 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7/16) ≤ t) (h4 : t ≤ (77/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/16) ≤ t ∧ t ≤ (77/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (317867/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/1048576) := imul_nn (317867/1048576) (349781/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (163/512) (15957/1048576) (by norm_num) hx2
  have hc2 : (9448769547/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1193141907/1250000000) := cos_encl2 _ (163/512) (isub (9448769547/10000000000) (1193141907/1250000000) (imul_nn (9496402541/10000000000) (4748751131/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-23816497/5000000000) (23816497/5000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (37314933/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1637309449/5000000000) := sin_encl2 _ (163/512) (iadd (37314933/125000000) (1637309449/5000000000) (imul_nn (3129725551/10000000000) (3130087987/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-144530911/10000000000) (144530911/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3269060681/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6749431459/10000000000) := imul_nn (3269060681/5000000000) (6749431459/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1032809867/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (92620231/400000000) := imul_nn (1032809867/5000000000) (92620231/400000000) hp2 hs2 (by norm_num)
  have hS2 : (8269060681/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16749431459/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1032809867/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (92620231/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (251995/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (277413/524288) := imul_nn (251995/524288) (277413/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (517/1024) (12709/524288) (by norm_num) hx3
  have hc3 : (8632487759/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4434782049/5000000000) := cos_encl2 _ (517/1024) (isub (8632487759/10000000000) (4434782049/5000000000) (imul_nn (874974021/1000000000) (8752311647/10000000000) pt32.1 hd3.1 (by norm_num)) (imul_px (-117252451/10000000000) (117252451/10000000000) pt32.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4623467289/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5049209131/10000000000) := sin_encl2 _ (517/1024) (iadd (4623467289/10000000000) (5049209131/10000000000) (imul_nn (967125529/2000000000) (193481951/400000000) pt32.2 hd3.1 (by norm_num)) (imul_px (-53040089/2500000000) (53040089/2500000000) pt32.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (300985251/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2560423357/5000000000) := imul_nn (300985251/625000000) (2560423357/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2579271239/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1457581551/5000000000) := imul_nn (2579271239/10000000000) (1457581551/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10676942689/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21870278173/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4644890973/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5230668877/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10935139087/10000000000) (-1000963377/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (10160699/50000000) (1258629699/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (902955753/625000000) (7681270071/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5544292761/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (787016577/1000000000) := iadd (5544292761/10000000000) (787016577/1000000000) (iadd (-8902999287/10000000000) (-1873093593/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2335581213/2500000000) (10525071371/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2615334439/10000000000) (-2177292643/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (7737813717/10000000000) (4372744653/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2774128189/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5402592093/10000000000) := isub (2774128189/10000000000) (5402592093/10000000000) (isub (2303923499/2000000000) (1314040581/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5544292761/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2774128189/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (77/160) (9686333/16777216) (5544292761/10000000000) (2774128189/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx17 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7/16) ≤ t) (h4 : t ≤ (77/160)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/16) ≤ t ∧ t ≤ (77/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (317867/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/1048576) := imul_nn (317867/1048576) (349781/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (163/512) (15957/1048576) (by norm_num) hx2
  have hc2 : (9448769547/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1193141907/1250000000) := cos_encl2 _ (163/512) (isub (9448769547/10000000000) (1193141907/1250000000) (imul_nn (9496402541/10000000000) (4748751131/5000000000) pt31.1 hd2.1 (by norm_num)) (imul_px (-23816497/5000000000) (23816497/5000000000) pt31.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (37314933/125000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1637309449/5000000000) := sin_encl2 _ (163/512) (iadd (37314933/125000000) (1637309449/5000000000) (imul_nn (3129725551/10000000000) (3130087987/10000000000) pt31.2 hd2.1 (by norm_num)) (imul_px (-144530911/10000000000) (144530911/10000000000) pt31.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6398022643/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3302402461/5000000000) := imul_nn (6398022643/10000000000) (3302402461/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2021357681/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2265889213/10000000000) := imul_nn (2021357681/10000000000) (2265889213/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16398022643/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8302402461/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2021357681/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2265889213/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1945875577/2500000000) (-3587067453/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (176868797/2000000000) (68153699/625000000) hT hI2 (by norm_num)
  have e3 := icmul (6398022643/5000000000) (3302402461/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5896886963/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3562967061/5000000000) := iadd (5896886963/10000000000) (3562967061/5000000000) (iadd (-6899158323/10000000000) (-3041837861/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3587067453/5000000000) (7991062369/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1062135569/10000000000) (-176868797/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (2021357681/5000000000) (2265889213/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (705340093/2000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (313155161/625000000) := isub (705340093/2000000000) (313155161/625000000) (isub (8058478891/10000000000) (4526598969/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5896886963/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (705340093/2000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (77/160) (1451135/2097152) (5896886963/10000000000) (705340093/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx18 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (77/160) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/160) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (87389/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (87389/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (357/1024) (4003/262144) (by norm_num) hx2
  have hc2 : (9345145511/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1890114307/2000000000) := cos_encl2 _ (357/1024) (isub (9345145511/10000000000) (1890114307/2000000000) (imul_nn (4698655321/5000000000) (2349601601/2500000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-52165131/10000000000) (52165131/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1636108871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1779823873/5000000000) := sin_encl2 _ (357/1024) (iadd (1636108871/5000000000) (1779823873/5000000000) (imul_nn (4269667/12500000) (213508243/625000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-71757929/5000000000) (71757929/5000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3233209107/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1336512959/2000000000) := imul_nn (3233209107/5000000000) (1336512959/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (452845349/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1258525827/5000000000) := imul_nn (452845349/2000000000) (1258525827/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8233209107/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3336512959/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (452845349/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1258525827/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (554379/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (604789/1048576) := imul_nn (554379/1048576) (604789/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (283/512) (25205/1048576) (by norm_num) hx3
  have hc3 : (2095565567/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4318560613/5000000000) := cos_encl2 _ (283/512) (isub (2095565567/2500000000) (4318560613/5000000000) (imul_nn (1701692471/2000000000) (8510921139/10000000000) pt34.1 hd3.1 (by norm_num)) (imul_px (-126200087/10000000000) (126200087/10000000000) pt34.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1261016773/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (681843003/1250000000) := sin_encl2 _ (283/512) (iadd (1261016773/2500000000) (681843003/1250000000) (imul_nn (2624323589/5000000000) (2625081969/5000000000) pt34.2 hd3.1 (by norm_num)) (imul_px (-102290043/5000000000) (102290043/5000000000) pt34.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4676171937/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (124666143/250000000) := imul_nn (4676171937/10000000000) (124666143/250000000) hp3 hc3 (by norm_num)
  have hi3 : (351738651/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (62985977/200000000) := imul_nn (351738651/1250000000) (62985977/200000000) hp3 hs3 (by norm_num)
  have hS3 : (21142590151/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4333842103/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5078135953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (708293813/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-5417302629/5000000000) (-9910589133/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2443852927/10000000000) (594966803/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (14028515811/10000000000) (373998429/250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (140944087/250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4012091021/5000000000) := iadd (140944087/250000000) (4012091021/5000000000) (iadd (-8390752331/10000000000) (-3467877559/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1017487151/1000000000) (11376335521/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-708293813/2500000000) (-2380376227/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1055215953/1250000000) (188957931/200000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3107351187/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5767783149/10000000000) := isub (3107351187/10000000000) (5767783149/10000000000) (isub (12555247737/10000000000) (14209510773/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (140944087/250000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3107351187/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (21/40) (9686333/16777216) (140944087/250000000) (3107351187/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx19 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (77/160) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/160) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (87389/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (87389/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (357/1024) (4003/262144) (by norm_num) hx2
  have hc2 : (9345145511/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1890114307/2000000000) := cos_encl2 _ (357/1024) (isub (9345145511/10000000000) (1890114307/2000000000) (imul_nn (4698655321/5000000000) (2349601601/2500000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-52165131/10000000000) (52165131/10000000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1636108871/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1779823873/5000000000) := sin_encl2 _ (357/1024) (iadd (1636108871/5000000000) (1779823873/5000000000) (imul_nn (4269667/12500000) (213508243/625000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-71757929/5000000000) (71757929/5000000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1581963987/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6539371073/10000000000) := imul_nn (1581963987/2500000000) (6539371073/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (443141789/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (19704931/80000000) := imul_nn (443141789/2000000000) (19704931/80000000) hp2 hs2 (by norm_num)
  have hS2 : (4081963987/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16539371073/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (443141789/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (19704931/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-7752830191/10000000000) (-7143436977/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1066309929/10000000000) (1293136097/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (1581963987/1250000000) (6539371073/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2984595817/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3614220633/5000000000) := iadd (2984595817/5000000000) (3614220633/5000000000) (iadd (-3343260131/5000000000) (-73128761/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3928890337/5000000000) (4341584907/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1154585801/10000000000) (-969372663/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (443141789/1000000000) (19704931/40000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3900920587/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (216253509/400000000) := isub (3900920587/10000000000) (216253509/400000000) (isub (8827153337/10000000000) (1967551123/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2984595817/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3900920587/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (21/40) (1451135/2097152) (2984595817/5000000000) (3900920587/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx20 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7/16) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/16) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (79453/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (79453/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (683/2048) (7971/262144) (by norm_num) hx2
  have hc2 : (1869026377/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1909714699/2000000000) := cos_encl2 _ (683/2048) (isub (1869026377/2000000000) (1909714699/2000000000) (imul_nn (1888933717/2000000000) (1889807359/2000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-995367/100000000) (995367/100000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (746163807/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3560801349/10000000000) := sin_encl2 _ (683/2048) (iadd (746163807/2500000000) (3560801349/10000000000) (imul_nn (817992909/2500000000) (3273484941/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-35914551/1250000000) (35914551/1250000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1514891713/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3232802749/5000000000) := imul_nn (1514891713/2500000000) (3232802749/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (483827251/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (602779483/2500000000) := imul_nn (483827251/2500000000) (602779483/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4014891713/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8232802749/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (483827251/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (602779483/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (251995/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (302501/524288) := imul_nn (251995/524288) (302501/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1083/2048) (25253/524288) (by norm_num) hx3
  have hc3 : (2095267689/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (554818051/625000000) := cos_encl2 _ (1083/2048) (isub (2095267689/2500000000) (554818051/625000000) (imul_nn (2156018009/2500000000) (539630471/625000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-759379/31250000) (759379/31250000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (231166311/500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (43687377/80000000) := sin_encl2 _ (1083/2048) (iadd (231166311/500000000) (43687377/80000000) (imul_nn (1007839611/2000000000) (504505029/1000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-83174367/2000000000) (83174367/2000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (527240281/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4785088753/10000000000) := imul_nn (527240281/1250000000) (4785088753/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1163385389/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (36795561/125000000) := imul_nn (1163385389/5000000000) (36795561/125000000) hp3 hs3 (by norm_num)
  have hS3 : (202774891/100000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21250694251/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2131039891/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1338690703/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1859435747/2000000000) (-1901014603/2500000000) hM hS3 (by norm_num)
  have e2 := imul_nn (29135311/156250000) (2811250477/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (1581720843/1250000000) (14355266259/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5221247913/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2390614581/2500000000) := iadd (5221247913/10000000000) (2390614581/2500000000) (iadd (-7432518831/10000000000) (-958561587/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8871401481/10000000000) (5578307241/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2342708731/10000000000) (-799139959/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (3490156167/5000000000) (110386683/125000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1638746759/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6519010879/10000000000) := isub (1638746759/10000000000) (6519010879/10000000000) (isub (10469681399/10000000000) (13499323213/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5221247913/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1638746759/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (21/40) (4521779/8388608) (5221247913/10000000000) (1638746759/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx21 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/20) ≤ t) (h4 : t ≤ (7/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (7/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (127193/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (159015/524288) := imul_nn (127193/524288) (159015/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (559/2048) (15911/524288) (by norm_num) hx2
  have hc2 : (9543556657/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (971161/1000000) := cos_encl2 _ (559/2048) (isub (9543556657/10000000000) (971161/1000000) (imul_nn (9625366089/10000000000) (1203725071/1250000000) pt30.1 hd2.1 (by norm_num)) (imul_px (-10226179/1250000000) (10226179/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2402241573/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (746992483/2500000000) := sin_encl2 _ (559/2048) (iadd (2402241573/10000000000) (746992483/2500000000) (imul_nn (2694485067/10000000000) (1347863219/5000000000) pt30.2 hd2.1 (by norm_num)) (imul_px (-146121747/5000000000) (146121747/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (283731571/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6297201347/10000000000) := imul_nn (283731571/500000000) (6297201347/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1428381053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (387491843/2000000000) := imul_nn (1428381053/10000000000) (387491843/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (783731571/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16297201347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1428381053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (387491843/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3055725253/5000000000) (-783731571/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (62491671/1250000000) (847638407/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (283731571/250000000) (6297201347/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (2868872851/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4761691623/5000000000) := iadd (2868872851/5000000000) (4761691623/5000000000) (iadd (-2805758569/5000000000) (-383877431/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5486120997/10000000000) (713002559/1000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-363273603/5000000000) (-357095263/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (1428381053/5000000000) (387491843/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (196829783/1000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (499981069/1000000000) := isub (196829783/1000000000) (499981069/1000000000) (isub (292160813/500000000) (1964143199/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (2868872851/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (196829783/1000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (7/16) (10878681/16777216) (2868872851/5000000000) (196829783/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx22 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7/16) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/16) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp7 rp8 h1 h2
  have hx2 : (79453/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (79453/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (683/2048) (7971/262144) (by norm_num) hx2
  have hc2 : (1869026377/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1909714699/2000000000) := cos_encl2 _ (683/2048) (isub (1869026377/2000000000) (1909714699/2000000000) (imul_nn (1888933717/2000000000) (1889807359/2000000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-995367/100000000) (995367/100000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (746163807/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3560801349/10000000000) := sin_encl2 _ (683/2048) (iadd (746163807/2500000000) (3560801349/10000000000) (imul_nn (817992909/2500000000) (3273484941/10000000000) pt35.2 hd2.1 (by norm_num)) (imul_px (-35914551/1250000000) (35914551/1250000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1389161843/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (619148523/1000000000) := imul_nn (1389161843/2500000000) (619148523/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (443671551/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1154447257/5000000000) := imul_nn (443671551/2500000000) (1154447257/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3889161843/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1619148523/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (443671551/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1154447257/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3035903481/5000000000) (-3889161843/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (388212607/5000000000) (60608481/500000000) hT hI2 (by norm_num)
  have e3 := icmul (1389161843/1250000000) (619148523/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1454478249/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9705978237/10000000000) := iadd (1454478249/2500000000) (9705978237/10000000000) (iadd (-1323845437/2500000000) (-2676992223/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (272241329/400000000) (4250264873/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-865835443/10000000000) (-443671551/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (443671551/1250000000) (1154447257/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (657978937/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5816992781/10000000000) := isub (657978937/2500000000) (5816992781/10000000000) (isub (906213097/1250000000) (9366365189/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1454478249/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (657978937/2500000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (21/40) (10878681/16777216) (1454478249/2500000000) (657978937/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx23 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6388771151/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3304796381/5000000000) := imul_nn (6388771151/10000000000) (3304796381/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1230386073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2716276943/10000000000) := imul_nn (1230386073/5000000000) (2716276943/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16388771151/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8304796381/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1230386073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2716276943/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4524608353/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (968457959/2000000000) := imul_nn (4524608353/10000000000) (968457959/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (190006573/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3378264237/10000000000) := imul_nn (190006573/625000000) (3378264237/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1307086219/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (21451882557/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2750438657/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (304727059/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4 : (381579/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (413557/524288) := imul_nn (381579/524288) (413557/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1553/2048) (15989/524288) (by norm_num) hx4
  have hc4 : (1409391631/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (7469777603/10000000000) := cos_encl2 _ (1553/2048) (isub (1409391631/2000000000) (7469777603/10000000000) (imul_nn (3628339919/5000000000) (90750699/125000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-209721683/10000000000) (209721683/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (332614153/500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1774573741/2500000000) := sin_encl2 _ (1553/2048) (iadd (332614153/500000000) (1774573741/2500000000) (imul_nn (3436845031/5000000000) (3438443981/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-110703501/5000000000) (110703501/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (421761757/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (933722423/2500000000) := imul_nn (421761757/1250000000) (933722423/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (3185123033/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3549148329/10000000000) := imul_nn (3185123033/10000000000) (3549148329/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (607186839/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (25186772249/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (8686000347/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (9643689509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-100747089/80000000) (-11384753231/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (2280075091/5000000000) (5484848409/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (421761757/312500000) (933722423/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (5463140281/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (4519826973/5000000000) := iadd (5463140281/10000000000) (4519826973/5000000000) (iadd (-8033235943/10000000000) (-2949952411/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12750923619/10000000000) (14324976717/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-964368951/2000000000) (-2035781331/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (3185123033/2500000000) (3549148329/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (525178593/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (320316467/500000000) := isub (525178593/2000000000) (320316467/500000000) (isub (16822486281/10000000000) (598338171/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5463140281/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (525178593/2000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (91/160) (4194305/8388608) (5463140281/10000000000) (525178593/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx24 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1250374541/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3233981341/5000000000) := imul_nn (1250374541/2000000000) (3233981341/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (301005347/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1329036337/5000000000) := imul_nn (301005347/1250000000) (1329036337/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3250374541/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8233981341/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (301005347/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1329036337/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2185953721/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4678867383/10000000000) := imul_nn (2185953721/5000000000) (4678867383/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2937504723/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (652850243/2000000000) := imul_nn (2937504723/10000000000) (652850243/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (20623780147/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4229366013/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5345547499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5922323889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9912576593/10000000000) (-4511451907/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (701603109/2500000000) (210520107/625000000) hT hI3 (by norm_num)
  have e3 := icmul (6557861163/5000000000) (14036602149/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6009558169/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8382020047/10000000000) := iadd (6009558169/10000000000) (8382020047/10000000000) (iadd (-7106164157/10000000000) (-2827291051/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10827484577/10000000000) (30068149/25000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2776089323/10000000000) (-233867703/1000000000) hM hI3 (by norm_num)
  have f3 := icmul (8812514169/10000000000) (1958550729/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1686703981/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (2995417377/5000000000) := isub (1686703981/5000000000) (2995417377/5000000000) (isub (13166161607/10000000000) (14803348923/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6009558169/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1686703981/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (91/160) (9359429/16777216) (6009558169/10000000000) (1686703981/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx25 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (91/160) ≤ t) (h4 : t ≤ (189/320)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (189/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (413377/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (429375/1048576) := imul_nn (413377/1048576) (429375/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (823/2048) (7999/1048576) (by norm_num) hx2
  have hc2 : (9173263899/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9233205421/10000000000) := cos_encl2 _ (823/2048) (isub (9173263899/10000000000) (9233205421/10000000000) (imul_nn (4601550383/5000000000) (4601684277/5000000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-29836867/10000000000) (29836867/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (76818911/200000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1990737031/5000000000) := sin_encl2 _ (823/2048) (iadd (76818911/200000000) (1990737031/5000000000) (imul_nn (3911152903/10000000000) (3911266709/10000000000) pt46.2 hd2.1 (by norm_num)) (imul_px (-70207353/10000000000) (70207353/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6347483909/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1305772741/2000000000) := imul_nn (6347483909/10000000000) (1305772741/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2657760677/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2815327973/10000000000) := imul_nn (2657760677/10000000000) (2815327973/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16347483909/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3305772741/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2657760677/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2815327973/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (163727/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (170097/262144) := imul_nn (163727/262144) (170097/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (163/256) (3185/262144) (by norm_num) hx3
  have hc3 : (3983839209/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112747799/10000000000) := cos_encl2 _ (163/256) (isub (3983839209/5000000000) (8112747799/10000000000) (imul_nn (8039916377/10000000000) (100506373/125000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-72237959/10000000000) (72237959/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5847474031/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6043294219/10000000000) := sin_encl2 _ (163/256) (iadd (5847474031/10000000000) (6043294219/10000000000) (imul_nn (1189032941/2000000000) (1189120709/2000000000) pt47.2 hd3.1 (by norm_num)) (imul_px (-48845337/5000000000) (48845337/5000000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2222445029/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4683898493/10000000000) := imul_nn (2222445029/5000000000) (4683898493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (652420387/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3489098563/10000000000) := imul_nn (652420387/2000000000) (3489098563/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20792373967/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10606381099/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1479965653/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (788053317/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10606381099/10000000000) (-9746425297/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (168346093/500000000) (3723551923/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6667335087/5000000000) (14051695479/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1219042187/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1605764421/2000000000) := iadd (1219042187/2000000000) (1605764421/2000000000) (iadd (-7239459239/10000000000) (-3011436687/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11825662693/10000000000) (6264393837/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-788053317/2500000000) (-2774935599/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1957261161/2000000000) (10467295689/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4133302603/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5894695137/10000000000) := isub (4133302603/10000000000) (5894695137/10000000000) (isub (3650149573/2500000000) (7840500471/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1219042187/2000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4133302603/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (189/320) (9686333/16777216) (1219042187/2000000000) (4133302603/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx26 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/320) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (189/320) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (107319/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (111305/262144) := imul_nn (107319/262144) (111305/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (427/1024) (1993/262144) (by norm_num) hx2
  have hc2 : (227801417/250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4586952291/5000000000) := cos_encl2 _ (427/1024) (isub (227801417/250000000) (4586952291/5000000000) (imul_nn (914284851/1000000000) (571444547/625000000) pt48.1 hd2.1 (by norm_num)) (imul_px (-3079183/1000000000) (3079183/1000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (796098561/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119634391/10000000000) := sin_encl2 _ (427/1024) (iadd (796098561/2000000000) (4119634391/10000000000) (imul_nn (253125317/625000000) (1012530531/2500000000) pt48.2 hd2.1 (by norm_num)) (imul_px (-69512267/10000000000) (69512267/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (78814141/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (648693167/1000000000) := imul_nn (78814141/125000000) (648693167/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (2754321069/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2913022101/10000000000) := imul_nn (2754321069/10000000000) (2913022101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (203814141/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1648693167/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2754321069/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2913022101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (679885/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705587/1048576) := imul_nn (679885/1048576) (705587/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1353/2048) (12851/1048576) (by norm_num) hx3
  have hc3 : (3910085997/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (3985586451/5000000000) := cos_encl2 _ (1353/2048) (isub (3910085997/5000000000) (3985586451/5000000000) (imul_nn (7895375951/10000000000) (1579193789/2000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-75203957/10000000000) (75203957/10000000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (241561111/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1558257343/2500000000) := sin_encl2 _ (1353/2048) (iadd (241561111/400000000) (1558257343/2500000000) (imul_nn (3067899077/5000000000) (6136258993/10000000000) pt49.2 hd3.1 (by norm_num)) (imul_px (-96770379/10000000000) (96770379/10000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2181300683/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1150540041/2500000000) := imul_nn (2181300683/5000000000) (1150540041/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (842240773/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (899660559/2500000000) := imul_nn (842240773/2500000000) (899660559/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (10333866323/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10544545917/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6123284161/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6511664337/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-10544545917/10000000000) (-9687999677/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3616564707/10000000000) (3988394407/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6543902049/5000000000) (3451620123/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (769977861/1250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4053437611/5000000000) := iadd (769977861/1250000000) (4053437611/5000000000) (iadd (-692798121/1000000000) (-569960527/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6103439797/5000000000) (12917068749/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3255832169/10000000000) (-57405789/200000000) hM hI3 (by norm_num)
  have f3 := icmul (2526722319/2500000000) (2698981677/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (133788823/312500000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3033005821/5000000000) := isub (133788823/312500000) (3033005821/5000000000) (isub (3769292261/2500000000) (8086450459/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (769977861/1250000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (133788823/312500000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (49/80) (9686333/16777216) (769977861/1250000000) (133788823/312500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx27 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (91/160) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (51617/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (51617/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (419/1024) (2015/131072) (by norm_num) hx2
  have hc2 : (9112227401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9235638437/10000000000) := cos_encl2 _ (419/1024) (isub (9112227401/10000000000) (9235638437/10000000000) (imul_nn (9173390853/10000000000) (1834894997/2000000000) pt50.1 hd2.1 (by norm_num)) (imul_px (-15290863/2500000000) (15290863/2500000000) pt50.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (959264307/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119609997/10000000000) := sin_encl2 _ (419/1024) (iadd (959264307/2500000000) (4119609997/10000000000) (imul_nn (1989049271/5000000000) (3978568683/10000000000) pt50.2 hd2.1 (by norm_num)) (imul_px (-70520657/5000000000) (70520657/5000000000) pt50.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1542535167/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3195323511/5000000000) := imul_nn (1542535167/2500000000) (3195323511/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (51963547/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (570117021/2000000000) := imul_nn (51963547/200000000) (570117021/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4042535167/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8195323511/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (51963547/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (570117021/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (655187/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705709/1048576) := imul_nn (655187/1048576) (705709/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1329/2048) (25261/1048576) (by norm_num) hx3
  have hc3 : (977429311/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112922363/10000000000) := cos_encl2 _ (1329/2048) (isub (977429311/1250000000) (8112922363/10000000000) (imul_nn (3982511217/5000000000) (7967334417/10000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-72793973/5000000000) (72793973/5000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (233984641/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6235248083/10000000000) := sin_encl2 _ (1329/2048) (iadd (233984641/400000000) (6235248083/10000000000) (imul_nn (3020777611/5000000000) (3021654443/5000000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-191939197/10000000000) (191939197/10000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2107485241/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4525919011/10000000000) := imul_nn (2107485241/5000000000) (4525919011/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1576581971/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3478429421/10000000000) := imul_nn (1576581971/5000000000) (3478429421/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (407702223/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20916566033/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1437835323/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3164507263/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1225580041/1250000000) (-557405383/625000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3271075359/10000000000) (1938260699/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (6322455723/5000000000) (13577757033/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6111346477/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8535792303/10000000000) := iadd (6111346477/10000000000) (8535792303/10000000000) (iadd (-6533564969/10000000000) (-504196473/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5797015983/5000000000) (1601424587/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-74168139/250000000) (-503242363/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (4729745913/5000000000) (10435288263/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1837477759/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (631863043/1000000000) := isub (1837477759/5000000000) (631863043/1000000000) (isub (14110243781/10000000000) (986132641/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6111346477/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1837477759/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (49/80) (9359429/16777216) (6111346477/10000000000) (1837477759/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx28 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/40) ≤ t) (h4 : t ≤ (91/160)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (91/160) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (190623/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (206689/524288) := imul_nn (190623/524288) (206689/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (8033/524288) (by norm_num) hx2
  have hc2 : (4616465721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9347373521/10000000000) := cos_encl2 _ (97/256) (isub (4616465721/5000000000) (9347373521/10000000000) (imul_nn (464480361/500000000) (9290697743/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-28337889/5000000000) (28337889/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (711252289/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1920697393/5000000000) := sin_encl2 _ (97/256) (iadd (711252289/2000000000) (1920697393/5000000000) (imul_nn (1849305511/5000000000) (3699045209/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-142349577/10000000000) (142349577/10000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1496703471/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3164683691/5000000000) := imul_nn (1496703471/2500000000) (3164683691/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2305949689/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (325139447/1250000000) := imul_nn (2305949689/10000000000) (325139447/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3996703471/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8164683691/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2305949689/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (325139447/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (151083/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (163797/262144) := imul_nn (151083/262144) (163797/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (6357/262144) (by norm_num) hx3
  have hc3 : (8110577281/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4193544751/5000000000) := cos_encl2 _ (615/1024) (isub (8110577281/10000000000) (4193544751/5000000000) (imul_nn (4123810251/5000000000) (8250046281/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-137043221/10000000000) (137043221/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1362383547/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5851323591/10000000000) := sin_encl2 _ (615/1024) (iadd (1362383547/2500000000) (5851323591/10000000000) (imul_nn (5649598063/10000000000) (1412814929/2500000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-1600511/80000000) (1600511/80000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2040895809/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (565120059/1250000000) := imul_nn (2040895809/5000000000) (565120059/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1371287283/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (315408613/1000000000) := imul_nn (1371287283/5000000000) (315408613/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (10034302751/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10425163927/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1009704851/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2877600853/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9122018437/10000000000) (-7525727063/10000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (2650475233/10000000000) (3273270971/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (6122687427/5000000000) (1695360177/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (115476633/200000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2327606331/2500000000) := iadd (115476633/200000000) (2327606331/2500000000) (iadd (-1617885801/2500000000) (-1063114023/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (329250559/312500000) (11858623967/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2517900747/10000000000) (-378639319/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (4113861849/5000000000) (946225839/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2966956093/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (768600127/1250000000) := isub (2966956093/10000000000) (768600127/1250000000) (isub (12429214483/10000000000) (7188262357/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (115476633/200000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2966956093/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (91/160) (4521779/8388608) (115476633/200000000) (2966956093/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx29 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (91/160) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (91/160) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (51617/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (51617/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (419/1024) (2015/131072) (by norm_num) hx2
  have hc2 : (9112227401/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9235638437/10000000000) := cos_encl2 _ (419/1024) (isub (9112227401/10000000000) (9235638437/10000000000) (imul_nn (9173390853/10000000000) (1834894997/2000000000) pt50.1 hd2.1 (by norm_num)) (imul_px (-15290863/2500000000) (15290863/2500000000) pt50.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (959264307/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4119609997/10000000000) := sin_encl2 _ (419/1024) (iadd (959264307/2500000000) (4119609997/10000000000) (imul_nn (1989049271/5000000000) (3978568683/10000000000) pt50.2 hd2.1 (by norm_num)) (imul_px (-70520657/5000000000) (70520657/5000000000) pt50.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (738568377/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (156342711/250000000) := imul_nn (738568377/1250000000) (156342711/250000000) hp2 hc2 (by norm_num)
  have hi2 : (155501449/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2789502857/10000000000) := imul_nn (155501449/625000000) (2789502857/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1988568377/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (406342711/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (155501449/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2789502857/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (655187/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (705709/1048576) := imul_nn (655187/1048576) (705709/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1329/2048) (25261/1048576) (by norm_num) hx3
  have hc3 : (977429311/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8112922363/10000000000) := cos_encl2 _ (1329/2048) (isub (977429311/1250000000) (8112922363/10000000000) (imul_nn (3982511217/5000000000) (7967334417/10000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-72793973/5000000000) (72793973/5000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (233984641/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6235248083/10000000000) := sin_encl2 _ (1329/2048) (iadd (233984641/400000000) (6235248083/10000000000) (imul_nn (3020777611/5000000000) (3021654443/5000000000) pt51.2 hd3.1 (by norm_num)) (imul_px (-191939197/10000000000) (191939197/10000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (983817213/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4373173949/10000000000) := imul_nn (983817213/2500000000) (4373173949/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1471961417/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (840259011/2500000000) := imul_nn (1471961417/5000000000) (840259011/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (4960953967/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20626882389/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2715973009/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6150538901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4512130523/5000000000) (-148828619/200000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3089419297/10000000000) (3767205077/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (2951451639/2500000000) (13119521847/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (5870964807/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (4722647987/5000000000) := iadd (5870964807/10000000000) (4722647987/5000000000) (iadd (-5934841749/10000000000) (-3674225873/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5643085137/5000000000) (1579245683/1250000000) hT hS3 (by norm_num)
  have f2 := imul_py (-269086077/1000000000) (-509244939/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (4415884251/5000000000) (2520777033/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1620020949/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1623264433/2500000000) := isub (1620020949/5000000000) (1623264433/2500000000) (isub (1332315003/1000000000) (7662413117/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (5870964807/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1620020949/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (49/80) (4521779/8388608) (5870964807/10000000000) (1620020949/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx30 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (49/80) ≤ t) (h4 : t ≤ (203/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (203/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (445165/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (461075/1048576) := imul_nn (445165/1048576) (461075/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (885/2048) (7955/1048576) (by norm_num) hx2
  have hc2 : (9048728243/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9112534669/10000000000) := cos_encl2 _ (885/2048) (isub (9048728243/10000000000) (9112534669/10000000000) (imul_nn (1816100159/2000000000) (9080762117/10000000000) pt52.1 hd2.1 (by norm_num)) (imul_px (-3971569/1250000000) (3971569/1250000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119038057/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (851388121/2000000000) := sin_encl2 _ (885/2048) (iadd (4119038057/10000000000) (851388121/2000000000) (imul_nn (418792907/1000000000) (523506199/1250000000) pt52.2 hd2.1 (by norm_num)) (imul_px (-68891013/10000000000) (68891013/10000000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1252262173/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3221768289/5000000000) := imul_nn (1252262173/2000000000) (3221768289/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (71254703/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3010112279/10000000000) := imul_nn (71254703/250000000) (3010112279/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3252262173/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8221768289/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (71254703/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3010112279/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (352793/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (365543/524288) := imul_nn (352793/524288) (365543/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1403/2048) (6375/524288) (by norm_num) hx3
  have hc3 : (7666312861/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7820754179/10000000000) := cos_encl2 _ (1403/2048) (isub (7666312861/10000000000) (7820754179/10000000000) (imul_nn (7743247289/10000000000) (7743819751/10000000000) pt53.1 hd3.1 (by norm_num)) (imul_px (-19233607/2500000000) (19233607/2500000000) pt53.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1558139083/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3210671831/5000000000) := sin_encl2 _ (1403/2048) (iadd (1558139083/2500000000) (3210671831/5000000000) (imul_nn (197709879/312500000) (3163591933/5000000000) pt53.2 hd3.1 (by norm_num)) (imul_px (-23539949/2500000000) (23539949/2500000000) pt53.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4276768719/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (564414481/1250000000) := imul_nn (4276768719/10000000000) (564414481/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (434615741/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1853682787/5000000000) := imul_nn (434615741/1250000000) (1853682787/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (641814987/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10479426213/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (98861157/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6717477853/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4 : (445165/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (461075/524288) := imul_nn (445165/524288) (461075/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (885/1024) (7955/524288) (by norm_num) hx4
  have hc4 : (1275178647/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1651863929/2500000000) := cos_encl2 _ (885/1024) (isub (1275178647/2000000000) (1651863929/2500000000) (imul_nn (6491300827/10000000000) (1623012031/2500000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-14425949/1250000000) (14425949/1250000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (75067573/100000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7704639991/10000000000) := sin_encl2 _ (885/1024) (iadd (75067573/100000000) (7704639991/10000000000) (imul_nn (1901315219/2500000000) (1521227283/2000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-12312947/1250000000) (12312947/1250000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (3052787173/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1651864323/5000000000) := imul_nn (3052787173/10000000000) (1651864323/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3594246571/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1926160457/5000000000) := imul_nn (3594246571/10000000000) (1926160457/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (23590866757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1516411317/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (9921360619/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10569798767/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1516411317/1250000000) (-1382277349/1250000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6076833379/10000000000) (6705216093/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (3052787173/2500000000) (1651864323/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1231338307/2000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (1772382377/2000000000) := iadd (1231338307/2000000000) (1772382377/2000000000) (iadd (-6054457157/10000000000) (-4353002699/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (225771967/156250000) (3847893717/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-660612423/1250000000) (-465063779/1000000000) hM hI4 (by norm_num)
  have f3 := icmul (3594246571/2500000000) (1926160457/1250000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1845380011/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (196858999/312500000) := isub (1845380011/5000000000) (196858999/312500000) (isub (9550021839/5000000000) (5169118563/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1231338307/2000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1845380011/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (203/320) (4194305/8388608) (1231338307/2000000000) (1845380011/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx31 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (203/320) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (203/320) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (230505/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (238487/524288) := imul_nn (230505/524288) (238487/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (229/512) (3991/524288) (by norm_num) hx2
  have hc2 : (4491573341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4524626979/5000000000) := cos_encl2 _ (229/512) (isub (4491573341/5000000000) (4524626979/5000000000) (imul_nn (1127008713/1250000000) (1127041367/1250000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-16461511/5000000000) (16461511/5000000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (425625783/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2196825941/5000000000) := sin_encl2 _ (229/512) (iadd (425625783/1000000000) (2196825941/5000000000) (imul_nn (4324892201/10000000000) (4325017511/10000000000) pt55.2 hd2.1 (by norm_num)) (imul_px (-68634371/10000000000) (68634371/10000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6215931389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1599697587/2500000000) := imul_nn (6215931389/10000000000) (1599697587/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (2945137999/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3106781773/10000000000) := imul_nn (2945137999/10000000000) (3106781773/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (16215931389/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4099697587/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2945137999/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3106781773/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (365393/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (378031/524288) := imul_nn (365393/524288) (378031/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (363/512) (6319/524288) (by norm_num) hx3
  have hc3 : (7511214111/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1533740933/2000000000) := cos_encl2 _ (363/512) (isub (7511214111/10000000000) (1533740933/2000000000) (imul_nn (7589683741/10000000000) (1518047007/2000000000) pt56.1 hd3.1 (by norm_num)) (imul_px (-7846963/1000000000) (7846963/1000000000) pt56.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3209338887/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6602113819/10000000000) := sin_encl2 _ (363/512) (iadd (3209338887/5000000000) (6602113819/10000000000) (imul_nn (1627539839/2500000000) (6510632237/10000000000) pt56.2 hd3.1 (by norm_num)) (imul_px (-45740791/5000000000) (45740791/5000000000) pt56.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1047561133/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (885505999/2000000000) := imul_nn (1047561133/2500000000) (885505999/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3580756593/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3811733303/10000000000) := imul_nn (3580756593/10000000000) (3811733303/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20406175921/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20826320343/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (101967103/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1729628769/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4 : (230505/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (238487/262144) := imul_nn (230505/262144) (238487/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (229/256) (3991/262144) (by norm_num) hx4
  have hc4 : (6139381413/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6377582649/10000000000) := cos_encl2 _ (229/256) (isub (6139381413/10000000000) (6377582649/10000000000) (imul_nn (1251623871/2000000000) (6258844707/10000000000) pt57.1 hd4.1 (by norm_num)) (imul_px (-59368971/5000000000) (59368971/5000000000) pt57.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7702966463/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (7894445347/10000000000) := sin_encl2 _ (229/256) (iadd (7702966463/10000000000) (7894445347/10000000000) (imul_nn (3899126987/5000000000) (1949789459/2500000000) pt57.2 hd4.1 (by norm_num)) (imul_px (-95287511/10000000000) (95287511/10000000000) pt57.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (2939544961/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (637758417/2000000000) := imul_nn (2939544961/10000000000) (637758417/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (3688191811/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (789444723/2000000000) := imul_nn (3688191811/10000000000) (789444723/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (11672860441/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6003778107/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10214086403/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (10865738691/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-6003778107/5000000000) (-10943306663/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6479561061/10000000000) (891330127/1250000000) hT hI4 (by norm_num)
  have e3 := icmul (2939544961/2500000000) (637758417/500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (6230184691/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (8942502693/10000000000) := iadd (6230184691/10000000000) (8942502693/10000000000) (iadd (-5527995153/10000000000) (-3812665647/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3702485421/2500000000) (15759917531/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2716434673/5000000000) (-4787853001/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (3688191811/2500000000) (789444723/500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (152356009/400000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (6440019633/10000000000) := isub (152356009/400000000) (6440019633/10000000000) (isub (3919558937/2000000000) (21192786877/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6230184691/10000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (152356009/400000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (21/32) (4194305/8388608) (6230184691/10000000000) (152356009/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx32 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (49/80) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (477449/1048576) := imul_nn (445175/1048576) (477449/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (901/2048) (16137/1048576) (by norm_num) hx2
  have hc2 : (359246129/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4556653871/5000000000) := cos_encl2 _ (901/2048) (isub (359246129/400000000) (4556653871/5000000000) (imul_nn (1130836847/1250000000) (9047766191/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-65541551/10000000000) (65541551/10000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119120113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2199052297/5000000000) := sin_encl2 _ (901/2048) (iadd (4119120113/10000000000) (2199052297/5000000000) (imul_nn (4258360191/10000000000) (1064716129/2500000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-69620039/5000000000) (69620039/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (243255469/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (252239987/400000000) := imul_nn (243255469/400000000) (252239987/400000000) hp2 hc2 (by norm_num)
  have hi2 : (557833983/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3043290859/10000000000) := imul_nn (557833983/2000000000) (3043290859/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (643255469/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (652239987/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (557833983/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3043290859/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (352631/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (352631/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1427/2048) (12681/524288) (by norm_num) hx3
  have hc3 : (7511679237/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1564872713/2000000000) := cos_encl2 _ (1427/2048) (isub (7511679237/10000000000) (1564872713/2000000000) (imul_nn (7666899759/10000000000) (7669143043/10000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-77610261/5000000000) (77610261/5000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3115061911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301494733/5000000000) := sin_encl2 _ (1427/2048) (iadd (3115061911/5000000000) (3301494733/5000000000) (imul_nn (320780903/500000000) (1604373807/2500000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-92747119/5000000000) (92747119/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (202453939/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (436494203/1000000000) := imul_nn (202453939/500000000) (436494203/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1679136007/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (368357963/1000000000) := imul_nn (1679136007/5000000000) (368357963/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (4026093101/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4134188341/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6147441929/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6726870489/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-387580157/400000000) (-4403539329/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3765308181/10000000000) (4414508759/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (607361817/500000000) (1309482609/1000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1555760149/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (8702256191/10000000000) := iadd (1555760149/2500000000) (8702256191/10000000000) (iadd (-185131117/312500000) (-4392569899/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12329910121/10000000000) (6782652747/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1576610271/5000000000) (-2689505843/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (5037408021/5000000000) (1105073889/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1984338537/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3321854997/5000000000) := isub (1984338537/5000000000) (3321854997/5000000000) (isub (3754853991/2500000000) (4179631509/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1555760149/2500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1984338537/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (21/32) (9359429/16777216) (1555760149/2500000000) (1984338537/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx33 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/32) ≤ t) (h4 : t ≤ (217/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (217/320) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (238427/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (246437/524288) := imul_nn (238427/524288) (246437/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (947/2048) (4005/524288) (by norm_num) hx2
  have hc2 : (8915495611/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8983911201/10000000000) := cos_encl2 _ (947/2048) (isub (8915495611/10000000000) (8983911201/10000000000) (imul_nn (4474786421/5000000000) (894983397/1000000000) pt60.1 hd2.1 (by norm_num)) (imul_px (-34077231/10000000000) (34077231/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (175699887/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4529361667/10000000000) := sin_encl2 _ (947/2048) (iadd (175699887/400000000) (4529361667/10000000000) (imul_nn (2230432171/5000000000) (8921989/20000000) pt60.2 hd2.1 (by norm_num)) (imul_px (-68367167/10000000000) (68367167/10000000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (6169119907/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (635258603/1000000000) := imul_nn (6169119907/10000000000) (635258603/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (3039409467/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (640548621/2000000000) := imul_nn (3039409467/10000000000) (640548621/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (16169119907/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1635258603/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3039409467/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (640548621/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (377919/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (390593/524288) := imul_nn (377919/524288) (390593/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1501/2048) (6337/524288) (by norm_num) hx3
  have hc3 : (367544861/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (300526839/400000000) := cos_encl2 _ (1501/2048) (isub (367544861/500000000) (300526839/400000000) (imul_nn (3715881323/5000000000) (7432305549/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-40432713/5000000000) (40432713/5000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (825003977/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (84752339/125000000) := sin_encl2 _ (1501/2048) (iadd (825003977/1250000000) (84752339/125000000) (imul_nn (1337973023/2000000000) (6690353821/10000000000) pt61.2 hd3.1 (by norm_num)) (imul_px (-89833299/10000000000) (89833299/10000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4100809327/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4337732551/10000000000) := imul_nn (4100809327/10000000000) (4337732551/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3681927691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1957272001/5000000000) := imul_nn (3681927691/10000000000) (1957272001/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10134964617/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20690318581/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3360668579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7117287107/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4 : (953709/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (985747/1048576) := imul_nn (953709/1048576) (985747/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (947/1024) (16019/1048576) (by norm_num) hx4
  have hc4 : (5897216533/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (6141892223/10000000000) := cos_encl2 _ (947/1024) (isub (5897216533/10000000000) (6141892223/10000000000) (imul_nn (300960157/500000000) (376244101/625000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-121986607/10000000000) (121986607/10000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7892134681/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2019249393/2500000000) := sin_encl2 _ (947/1024) (iadd (7892134681/10000000000) (2019249393/2500000000) (imul_nn (7984100231/10000000000) (3992516011/5000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-1839311/200000000) (1839311/200000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (352949507/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (767736711/2500000000) := imul_nn (352949507/1250000000) (767736711/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (755753167/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4038499749/10000000000) := imul_nn (755753167/2000000000) (4038499749/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2309352529/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (950450617/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10500102993/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1394473357/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-11880632713/10000000000) (-10825089979/10000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6890692589/10000000000) (3782508981/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (352949507/312500000) (767736711/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (63044441/100000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9023715359/10000000000) := iadd (63044441/100000000) (9023715359/10000000000) (iadd (-1247485031/2500000000) (-3260072017/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15155125971/10000000000) (16113108117/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1394473357/2500000000) (-4921923277/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (755753167/500000000) (4038499749/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (980762563/2500000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1315187641/2000000000) := isub (980762563/2500000000) (1315187641/2000000000) (isub (627407789/312500000) (4338200309/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (63044441/100000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (980762563/2500000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (1/2) (17/32) (217/320) (4194305/8388608) (63044441/100000000) (980762563/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx34 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (217/320) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (217/320) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (492699/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (492699/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (489/1024) (8037/1048576) (by norm_num) hx2
  have hc2 : (4422899547/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8916512939/10000000000) := cos_encl2 _ (489/1024) (isub (4422899547/5000000000) (8916512939/10000000000) (imul_nn (4440512789/5000000000) (1776257291/2000000000) pt63.1 hd2.1 (by norm_num)) (imul_px (-8806621/2500000000) (8806621/2500000000) pt63.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (226387109/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4664021627/10000000000) := sin_encl2 _ (489/1024) (iadd (226387109/500000000) (4664021627/10000000000) (imul_nn (4595814403/10000000000) (1148987351/2500000000) pt63.2 hd2.1 (by norm_num)) (imul_px (-68072223/10000000000) (68072223/10000000000) pt63.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1530223267/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6304928251/10000000000) := imul_nn (1530223267/2500000000) (6304928251/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (24476507/78125000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1648981049/5000000000) := imul_nn (24476507/78125000) (1648981049/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4030223267/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16304928251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24476507/78125000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1648981049/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp26 rp27 h1 h2
  have hx3 : (780815/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806385/1048576) := imul_nn (780815/1048576) (806385/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (775/1024) (12785/1048576) (by norm_num) hx3
  have hc3 : (7185863041/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1838459987/2500000000) := cos_encl2 _ (775/1024) (isub (7185863041/10000000000) (1838459987/2500000000) (imul_nn (1453916259/2000000000) (3635060847/5000000000) pt64.1 hd3.1 (by norm_num)) (imul_px (-41859127/5000000000) (41859127/5000000000) pt64.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (169427319/250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (869361043/1250000000) := sin_encl2 _ (775/1024) (iadd (169427319/250000000) (869361043/1250000000) (imul_nn (6865735363/10000000000) (6866245741/10000000000) pt64.2 hd3.1 (by norm_num)) (imul_px (-88642603/10000000000) (88642603/10000000000) pt64.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4008742511/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4245742713/10000000000) := imul_nn (4008742511/10000000000) (4245742713/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (189035191/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (401540783/1000000000) := imul_nn (189035191/500000000) (401540783/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (20129635579/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (5137667741/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1728424179/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (914171241/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4 : (985399/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017545/1048576) := imul_nn (985399/1048576) (1017545/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (489/512) (16073/1048576) (by norm_num) hx4
  have hc4 : (2824818251/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1475146157/2500000000) := cos_encl2 _ (489/512) (isub (2824818251/5000000000) (1475146157/2500000000) (imul_nn (2887385657/5000000000) (721931227/1250000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-31283703/2500000000) (31283703/2500000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (8074101129/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1650423417/2000000000) := sin_encl2 _ (489/512) (iadd (8074101129/10000000000) (1650423417/2000000000) (imul_nn (8162629577/10000000000) (8163588637/10000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-1383257/156250000) (1383257/156250000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (84532949/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1475146509/5000000000) := imul_nn (84532949/312500000) (1475146509/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (3865891641/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4126059527/10000000000) := imul_nn (3865891641/10000000000) (4126059527/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (22834689947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11750481991/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10779588357/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2287885891/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp67 rp68 h1 h2
  have hx5 : (1144171/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1181333/1048576) := imul_nn (1144171/1048576) (1181333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2271/2048) (18581/1048576) (by norm_num) hx5
  have hc5 : (537156547/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (4615216037/10000000000) := cos_encl2 _ (2271/2048) (isub (537156547/1250000000) (4615216037/10000000000) (imul_nn (4455884357/10000000000) (557073007/1250000000) pt66.1 hd5.1 (by norm_num)) (imul_px (-158631981/10000000000) (158631981/10000000000) pt66.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1774330763/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1806200527/2000000000) := sin_encl2 _ (2271/2048) (iadd (1774330763/2000000000) (1806200527/2000000000) (imul_nn (2237656369/2500000000) (4476015487/5000000000) pt66.2 hd5.1 (by norm_num)) (imul_px (-78971661/10000000000) (78971661/10000000000) pt66.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (114220193/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2063988159/10000000000) := imul_nn (114220193/625000000) (2063988159/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (377291133/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2019394363/5000000000) := imul_nn (377291133/1000000000) (2019394363/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4932442607/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25564952141/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14552499687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15478218181/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-12782476071/10000000000) (-289010309/250000000) hM hS5 (by norm_num)
  have e2 := imul_nn (197368277/200000000) (10834752727/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (114220193/125000000) (2063988159/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (6223553219/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (4797140581/5000000000) := iadd (6223553219/10000000000) (4797140581/5000000000) (iadd (-2914062221/10000000000) (-725659633/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8362031607/5000000000) (17895466499/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7739109091/10000000000) (-1705371057/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (377291133/200000000) (2019394363/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (837900953/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (338500947/500000000) := isub (837900953/2500000000) (338500947/500000000) (isub (11772773721/5000000000) (2563457559/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6223553219/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (837900953/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (7/10) (3751501/8388608) (6223553219/10000000000) (837900953/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx35 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5988630419/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6216664647/10000000000) := imul_nn (5988630419/10000000000) (6216664647/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2974968213/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3229708371/10000000000) := imul_nn (2974968213/10000000000) (3229708371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15988630419/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16216664647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2974968213/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3229708371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp44 rp45 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806639/1048576) := imul_nn (755985/1048576) (806639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (763/1024) (25327/1048576) (by norm_num) hx3
  have hc3 : (3592082151/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7513860623/10000000000) := cos_encl2 _ (763/1024) (isub (3592082151/5000000000) (7513860623/10000000000) (imul_nn (7347940449/10000000000) (1837521119/2500000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-163776147/10000000000) (163776147/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601069783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1391622259/2000000000) := sin_encl2 _ (763/1024) (iadd (6601069783/10000000000) (1391622259/2000000000) (imul_nn (1694650397/2500000000) (678057949/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-35506361/2000000000) (35506361/2000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1936267931/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4191723169/10000000000) := imul_nn (1936267931/5000000000) (4191723169/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (444778237/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1940844913/5000000000) := imul_nn (444778237/1250000000) (1940844913/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19861166281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2551048477/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6533194109/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7111398197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp72 rp73 h1 h2
  have hx4 : (953655/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1017545/1048576) := imul_nn (953655/1048576) (1017545/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1925/2048) (31945/1048576) (by norm_num) hx4
  have hc4 : (5649603151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1536091621/2500000000) := cos_encl2 _ (1925/2048) (isub (5649603151/10000000000) (1536091621/2500000000) (imul_nn (736952027/1250000000) (5898353419/10000000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-49202613/2000000000) (49202613/2000000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1541366/1953125) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (8254929493/10000000000) := sin_encl2 _ (1925/2048) (iadd (1541366/1953125) (8254929493/10000000000) (imul_nn (8071488001/10000000000) (2018808853/2500000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-179694081/10000000000) (179694081/10000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (64758841/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (735483413/2500000000) := imul_nn (64758841/250000000) (735483413/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (452300289/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (247029687/625000000) := imul_nn (452300289/1250000000) (247029687/625000000) hp4 hs4 (by norm_num)
  have hS4 : (22451519921/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5837580367/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10151596421/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (11063873189/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10945463189/10000000000) (-1964507993/2000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (6661985151/10000000000) (7744711233/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (64758841/62500000) (735483413/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (3038968261/5000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2422476469/2500000000) := iadd (3038968261/5000000000) (2422476469/2500000000) (iadd (-2141739019/5000000000) (-519457183/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3683452487/2500000000) (4086306257/2500000000) hT hS4 (by norm_num)
  have f2 := imul_py (-2593095279/5000000000) (-2220661717/5000000000) hM hI4 (by norm_num)
  have f3 := icmul (452300289/312500000) (247029687/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (1682616707/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (3528903169/5000000000) := isub (1682616707/5000000000) (3528903169/5000000000) (isub (9587566691/5000000000) (10765707793/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3038968261/5000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1682616707/5000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (17/32) (9/16) (7/10) (8032961/16777216) (3038968261/5000000000) (1682616707/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx36 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (49/80) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (477449/1048576) := imul_nn (445175/1048576) (477449/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (901/2048) (16137/1048576) (by norm_num) hx2
  have hc2 : (359246129/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4556653871/5000000000) := cos_encl2 _ (901/2048) (isub (359246129/400000000) (4556653871/5000000000) (imul_nn (1130836847/1250000000) (9047766191/10000000000) pt58.1 hd2.1 (by norm_num)) (imul_px (-65541551/10000000000) (65541551/10000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119120113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2199052297/5000000000) := sin_encl2 _ (901/2048) (iadd (4119120113/10000000000) (2199052297/5000000000) (imul_nn (4258360191/10000000000) (1064716129/2500000000) pt58.2 hd2.1 (by norm_num)) (imul_px (-69620039/5000000000) (69620039/5000000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1455888987/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6170874913/10000000000) := imul_nn (1455888987/2500000000) (6170874913/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (667729573/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1489039659/5000000000) := imul_nn (667729573/2500000000) (1489039659/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3955888987/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16170874913/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (667729573/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1489039659/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (352631/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (352631/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1427/2048) (12681/524288) (by norm_num) hx3
  have hc3 : (7511679237/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1564872713/2000000000) := cos_encl2 _ (1427/2048) (isub (7511679237/10000000000) (1564872713/2000000000) (imul_nn (7666899759/10000000000) (7669143043/10000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-77610261/5000000000) (77610261/5000000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3115061911/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3301494733/5000000000) := sin_encl2 _ (1427/2048) (iadd (3115061911/5000000000) (3301494733/5000000000) (imul_nn (320780903/500000000) (1604373807/2500000000) pt59.2 hd3.1 (by norm_num)) (imul_px (-92747119/5000000000) (92747119/5000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3780385573/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2108814887/5000000000) := imul_nn (3780385573/10000000000) (2108814887/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (78385503/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1779631323/5000000000) := imul_nn (78385503/250000000) (1779631323/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19603941521/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20388504687/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1451584603/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1634335491/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8919970801/10000000000) (-735147807/1000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (3556382277/10000000000) (536266333/1250000000) hT hI3 (by norm_num)
  have e3 := icmul (11341156719/10000000000) (6326444661/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (1195513639/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2397885479/2500000000) := iadd (1195513639/2000000000) (2397885479/2500000000) (iadd (-1340897131/2500000000) (-1530673703/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12007414181/10000000000) (13379956201/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-286008711/1000000000) (-272172113/1250000000) hM hI3 (by norm_num)
  have f3 := icmul (235156509/250000000) (5338893969/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3507003147/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6833782951/10000000000) := isub (3507003147/10000000000) (6833782951/10000000000) (isub (2836958217/2000000000) (16240043311/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1195513639/2000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3507003147/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (21/32) (4521779/8388608) (1195513639/2000000000) (3507003147/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx37 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp74 rp75 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1172061299/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3041727077/5000000000) := imul_nn (1172061299/2000000000) (3041727077/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2911220817/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1580251141/5000000000) := imul_nn (2911220817/10000000000) (1580251141/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3172061299/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8041727077/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2911220817/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1580251141/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp76 rp77 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (806639/1048576) := imul_nn (755985/1048576) (806639/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (763/1024) (25327/1048576) (by norm_num) hx3
  have hc3 : (3592082151/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7513860623/10000000000) := cos_encl2 _ (763/1024) (isub (3592082151/5000000000) (7513860623/10000000000) (imul_nn (7347940449/10000000000) (1837521119/2500000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-163776147/10000000000) (163776147/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601069783/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1391622259/2000000000) := sin_encl2 _ (763/1024) (iadd (6601069783/10000000000) (1391622259/2000000000) (imul_nn (1694650397/2500000000) (678057949/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-35506361/2000000000) (35506361/2000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3741841593/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (405025687/1000000000) := imul_nn (3741841593/10000000000) (405025687/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3438139279/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3750686829/10000000000) := imul_nn (3438139279/10000000000) (3750686829/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2450268511/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1258356939/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (198417503/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6911189111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8808498573/10000000000) (-398168633/500000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4166767563/10000000000) (2418916189/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (11225524779/10000000000) (1215077061/1000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (6583793769/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1128153791/1250000000) := iadd (6583793769/10000000000) (1128153791/1250000000) (iadd (-464173101/1000000000) (-1562770141/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6431954841/5000000000) (14093597717/10000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3023645237/10000000000) (-2579427539/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10314417837/10000000000) (11252060487/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2095638367/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6802825117/10000000000) := isub (2095638367/5000000000) (6802825117/10000000000) (isub (15443337221/10000000000) (8558621477/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6583793769/10000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2095638367/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (19/32) (7/10) (4521779/8388608) (6583793769/10000000000) (2095638367/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx38 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/32) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp78 rp79 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509139/1048576) := imul_nn (476973/1048576) (509139/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (963/2048) (16083/1048576) (by norm_num) hx2
  have hc2 : (8844168251/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4492101251/5000000000) := cos_encl2 _ (963/2048) (isub (8844168251/10000000000) (4492101251/5000000000) (imul_nn (4456830537/5000000000) (8914709679/10000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-69492823/10000000000) (69492823/10000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393511969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4667511547/10000000000) := sin_encl2 _ (963/2048) (iadd (4393511969/10000000000) (4667511547/10000000000) (imul_nn (566280661/1250000000) (1132694557/2500000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-136733319/10000000000) (136733319/10000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1433683051/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5953098411/10000000000) := imul_nn (1433683051/2500000000) (5953098411/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (569767871/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1546389653/5000000000) := imul_nn (569767871/2000000000) (1546389653/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3933683051/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15953098411/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (569767871/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1546389653/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-648094623/1000000000) (-184391393/312500000) hM hS2 (by norm_num)
  have e2 := imul_nn (934775413/5000000000) (432989103/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (1433683051/1250000000) (5953098411/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1714517251/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (8170617761/10000000000) := iadd (1714517251/2500000000) (8170617761/10000000000) (iadd (-1152848851/2500000000) (-3735579061/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1290739751/1250000000) (1395896111/1250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-628220797/5000000000) (-534157379/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (569767871/1000000000) (1546389653/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2604337077/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1681482943/2500000000) := isub (2604337077/5000000000) (1681482943/2500000000) (isub (5697116383/5000000000) (6211805241/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1714517251/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2604337077/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (19/32) (5/8) (7/10) (11116893/16777216) (1714517251/2500000000) (2604337077/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx39 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (21/40) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2 : (47649/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (47649/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/2048) (3999/131072) (by norm_num) hx2
  have hc2 : (4556105663/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9350779373/10000000000) := cos_encl2 _ (807/2048) (isub (4556105663/5000000000) (9350779373/10000000000) (imul_nn (2307336637/2500000000) (9233644151/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_px (-58567611/5000000000) (58567611/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (111116933/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1030241193/2500000000) := sin_encl2 _ (807/2048) (iadd (111116933/312500000) (1030241193/2500000000) (imul_nn (1918729933/5000000000) (1919623381/5000000000) pt80.2 hd2.1 (by norm_num)) (imul_px (-28171801/1000000000) (28171801/1000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5658034119/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3031615791/5000000000) := imul_nn (5658034119/10000000000) (3031615791/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (551965599/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1336057817/5000000000) := imul_nn (551965599/2500000000) (1336057817/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15658034119/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8031615791/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (551965599/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1336057817/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1505927961/2500000000) (-2446567831/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1159127757/10000000000) (818335413/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (5658034119/5000000000) (3031615791/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (6451484151/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1108749791/1250000000) := iadd (6451484151/10000000000) (1108749791/1250000000) (iadd (-4864584087/10000000000) (-814116209/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1027558489/1250000000) (76865073/78125000) hT hS2 (by norm_num)
  have f2 := imul_py (-1002043363/10000000000) (-344978499/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (551965599/1250000000) (1336057817/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1783096821/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1285009583/2000000000) := isub (1783096821/5000000000) (1285009583/2000000000) (isub (891042491/1000000000) (10840772707/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (6451484151/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1783096821/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (11/16) (49/80) (10878681/16777216) (6451484151/10000000000) (1783096821/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx40 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (21/40) ≤ t) (h4 : t ≤ (49/80)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (49/80) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (47649/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (55647/131072) := imul_nn (47649/131072) (55647/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (807/2048) (3999/131072) (by norm_num) hx2
  have hc2 : (4556105663/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (9350779373/10000000000) := cos_encl2 _ (807/2048) (isub (4556105663/5000000000) (9350779373/10000000000) (imul_nn (2307336637/2500000000) (9233644151/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_px (-58567611/5000000000) (58567611/5000000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (111116933/312500000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1030241193/2500000000) := sin_encl2 _ (807/2048) (iadd (111116933/312500000) (1030241193/2500000000) (imul_nn (1918729933/5000000000) (1919623381/5000000000) pt80.2 hd2.1 (by norm_num)) (imul_px (-28171801/1000000000) (28171801/1000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5418152011/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5806170669/10000000000) := imul_nn (5418152011/10000000000) (5806170669/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (422851253/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (319853349/1250000000) := imul_nn (422851253/2000000000) (319853349/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15418152011/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15806170669/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (422851253/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (319853349/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-987885667/2000000000) (-1927269001/5000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1109984539/10000000000) (1567281411/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (5418152011/5000000000) (5806170669/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (3503430113/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9325084747/10000000000) := iadd (3503430113/5000000000) (9325084747/10000000000) (iadd (-957360949/2500000000) (-2287256591/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1618905961/2000000000) (1936255907/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-799633373/10000000000) (-264282033/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (422851253/1000000000) (319853349/625000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3505440287/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3126200189/5000000000) := isub (3505440287/10000000000) (3126200189/5000000000) (isub (8623093871/10000000000) (2620228227/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3503430113/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3505440287/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (49/80) (10417461/16777216) (3503430113/5000000000) (3505440287/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx41 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (49/80) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp81 rp82 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509193/1048576) := imul_nn (445175/1048576) (509193/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (233/512) (32009/1048576) (by norm_num) hx2
  have hc2 : (8843909479/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4558219661/5000000000) := cos_encl2 _ (233/512) (isub (8843909479/10000000000) (4558219661/5000000000) (imul_nn (2244520469/2500000000) (359290677/400000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-134172397/10000000000) (134172397/10000000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119082877/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4669519021/10000000000) := sin_encl2 _ (233/512) (iadd (4119082877/10000000000) (4669519021/10000000000) (imul_nn (2196638503/5000000000) (1098831223/2500000000) pt85.2 hd2.1 (by norm_num)) (imul_px (-274194129/10000000000) (274194129/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (686429723/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2955640413/5000000000) := imul_nn (686429723/1250000000) (2955640413/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2557657041/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (605561827/2000000000) := imul_nn (2557657041/10000000000) (605561827/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1936429723/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7955640413/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2557657041/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (605561827/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp87 rp88 h1 h2
  have hx3 : (352793/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (403431/524288) := imul_nn (352793/524288) (403431/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1477/2048) (25319/524288) (by norm_num) hx3
  have hc3 : (7182575189/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (7829059439/10000000000) := cos_encl2 _ (1477/2048) (isub (7182575189/10000000000) (7829059439/10000000000) (imul_nn (375071931/500000000) (938774501/1250000000) pt86.1 hd3.1 (by norm_num)) (imul_px (-318863431/10000000000) (318863431/10000000000) pt86.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (389526013/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6965482687/10000000000) := sin_encl2 _ (1477/2048) (iadd (389526013/625000000) (6965482687/10000000000) (imul_nn (1648774949/2500000000) (6602799099/10000000000) pt86.2 hd3.1 (by norm_num)) (imul_px (-90670897/2500000000) (90670897/2500000000) pt86.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (210930417/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3940115113/10000000000) := imul_nn (210930417/625000000) (3940115113/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (146421707/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1752752283/5000000000) := imul_nn (146421707/500000000) (1752752283/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2358290557/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19851395939/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5486091181/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6533313701/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-3722136739/5000000000) (-736965799/1250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (52503607/156250000) (4573319591/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (632791251/625000000) (11820345339/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (3020308693/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (5248969269/5000000000) := iadd (3020308693/5000000000) (5248969269/5000000000) (iadd (-408404263/1000000000) (-1322406801/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11555623729/10000000000) (6947988579/5000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1224996319/5000000000) (-857201747/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (439265121/500000000) (5258256849/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (110140541/400000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (472541711/625000000) := isub (110140541/400000000) (472541711/625000000) (isub (13270027223/10000000000) (4086492449/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3020308693/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (110140541/400000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (5/8) (11/16) (7/10) (2110859/4194304) (3020308693/5000000000) (110140541/400000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx42 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (49/80) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (49/80) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp83 rp84 h1 h2
  have hx2 : (445175/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509193/1048576) := imul_nn (445175/1048576) (509193/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (233/512) (32009/1048576) (by norm_num) hx2
  have hc2 : (8843909479/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4558219661/5000000000) := cos_encl2 _ (233/512) (isub (8843909479/10000000000) (4558219661/5000000000) (imul_nn (2244520469/2500000000) (359290677/400000000) pt85.1 hd2.1 (by norm_num)) (imul_px (-134172397/10000000000) (134172397/10000000000) pt85.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4119082877/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4669519021/10000000000) := sin_encl2 _ (233/512) (iadd (4119082877/10000000000) (4669519021/10000000000) (imul_nn (2196638503/5000000000) (1098831223/2500000000) pt85.2 hd2.1 (by norm_num)) (imul_px (-274194129/10000000000) (274194129/10000000000) pt85.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (82165919/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5660662121/10000000000) := imul_nn (82165919/156250000) (5660662121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2449220763/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (724860017/2500000000) := imul_nn (2449220763/10000000000) (724860017/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (238415919/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15660662121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2449220763/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (724860017/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-4893956913/10000000000) (-238415919/625000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1500147717/10000000000) (126850503/625000000) hT hI2 (by norm_num)
  have e3 := icmul (82165919/78125000) (5660662121/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1780857109/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4768138793/5000000000) := iadd (1780857109/2500000000) (4768138793/5000000000) (iadd (-848452299/2500000000) (-13945677/78125000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1168238003/1250000000) (2192492697/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-453037511/5000000000) (-61230519/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (2449220763/5000000000) (724860017/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2079664539/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (6970096981/10000000000) := isub (2079664539/5000000000) (6970096981/10000000000) (isub (4979104607/5000000000) (11868538507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1780857109/2500000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2079664539/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (11/16) (3/4) (7/10) (10417461/16777216) (1780857109/2500000000) (2079664539/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx43 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (7/20) ≤ t) (h4 : t ≤ (21/40)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7/20) ≤ t ∧ t ≤ (21/40) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp18 rp19 h1 h2
  have hx2 : (63581/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (95395/262144) := imul_nn (63581/262144) (95395/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (621/2048) (15907/262144) (by norm_num) hx2
  have hc2 : (9345030997/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4862490879/5000000000) := cos_encl2 _ (621/2048) (isub (9345030997/10000000000) (4862490879/5000000000) (imul_nn (1905244211/2000000000) (95437917/100000000) pt89.1 hd2.1 (by norm_num)) (imul_px (-90595029/5000000000) (90595029/5000000000) pt89.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2401355539/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (891273719/2500000000) := sin_encl2 _ (621/2048) (iadd (2401355539/10000000000) (891273719/2500000000) (imul_nn (372559567/1250000000) (2985973879/10000000000) pt89.2 hd2.1 (by norm_num)) (imul_px (-579120997/10000000000) (579120997/10000000000) pt89.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (292032149/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1156502061/2000000000) := imul_nn (292032149/625000000) (1156502061/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (1200677483/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1059909333/5000000000) := imul_nn (1200677483/10000000000) (1059909333/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (917032149/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3156502061/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1200677483/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1059909333/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-3945627577/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (420237119/10000000000) (1391131/12500000) hT hI2 (by norm_num)
  have e3 := icmul (292032149/312500000) (1156502061/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (581963831/1000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1267792541/1000000000) := iadd (581963831/1000000000) (1267792541/1000000000) (iadd (-1762695229/5000000000) (1391131/12500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2567690017/5000000000) (8285817911/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-529954667/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (1200677483/5000000000) (1059909333/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (447871351/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1603604403/2500000000) := isub (447871351/5000000000) (1603604403/2500000000) (isub (2567690017/5000000000) (4407886289/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (581963831/1000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (447871351/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (1) (21/40) (9975795/16777216) (581963831/1000000000) (447871351/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx44 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (7/8)) (h3 : (21/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (-1/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (9147839/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp91 rp92 h1 h2
  have hx2 : (381083/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (381083/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (869/2048) (63845/1048576) (by norm_num) hx2
  have hc2 : (1769127873/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (936387569/1000000000) := cos_encl2 _ (869/2048) (isub (1769127873/2000000000) (936387569/1000000000) (imul_nn (1819262251/2000000000) (45566019/50000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-25067189/1000000000) (25067189/1000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3554468969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (29199111/62500000) := sin_encl2 _ (869/2048) (iadd (3554468969/10000000000) (29199111/62500000) (imul_nn (2054673839/5000000000) (4116979051/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_px (-554878709/10000000000) (554878709/10000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (241155877/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2783897647/5000000000) := imul_nn (241155877/500000000) (2783897647/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (387617467/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2777903991/10000000000) := imul_nn (387617467/2000000000) (2777903991/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (741155877/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7783897647/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (387617467/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2777903991/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-486493603/1250000000) (-463222423/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (20349917/200000000) (972266397/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (241155877/250000000) (2783897647/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (3385891053/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1122723369/1000000000) := iadd (3385891053/5000000000) (1122723369/1000000000) (iadd (-1437226487/5000000000) (45821551/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1945534177/2500000000) (5448728353/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-347237999/5000000000) (-60565229/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (387617467/1000000000) (2777903991/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1234294821/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3857879017/5000000000) := isub (1234294821/5000000000) (3857879017/5000000000) (isub (1003049703/1250000000) (362247897/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3385891053/5000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1234294821/5000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (7/8) (7/10) (9975795/16777216) (3385891053/5000000000) (1234294821/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx45 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21/40) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/40) ≤ t ∧ t ≤ (7/10) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2 : (381083/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (508773/1048576) := imul_nn (381083/1048576) (508773/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (869/2048) (63845/1048576) (by norm_num) hx2
  have hc2 : (1769127873/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (936387569/1000000000) := cos_encl2 _ (869/2048) (isub (1769127873/2000000000) (936387569/1000000000) (imul_nn (1819262251/2000000000) (45566019/50000000) pt90.1 hd2.1 (by norm_num)) (imul_px (-25067189/1000000000) (25067189/1000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3554468969/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (29199111/62500000) := sin_encl2 _ (869/2048) (iadd (3554468969/10000000000) (29199111/62500000) (imul_nn (2054673839/5000000000) (4116979051/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_px (-554878709/10000000000) (554878709/10000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1105704657/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2552845301/5000000000) := imul_nn (1105704657/2500000000) (2552845301/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (88861703/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (509469819/2000000000) := imul_nn (88861703/500000000) (509469819/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3605704657/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7552845301/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (88861703/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (509469819/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-944105663/5000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (933047881/10000000000) (1783144367/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (1105704657/1250000000) (2552845301/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (7890473811/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (11994525571/10000000000) := iadd (7890473811/10000000000) (11994525571/10000000000) (iadd (-191032689/2000000000) (1783144367/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7571979779/10000000000) (5286991711/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-318418637/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (88861703/250000000) (509469819/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2477281589/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7337933939/10000000000) := isub (2477281589/10000000000) (7337933939/10000000000) (isub (7571979779/10000000000) (10892402059/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7890473811/10000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2477281589/10000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (7/8) (1) (7/10) (2286961/4194304) (7890473811/10000000000) (2477281589/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

-- @@PRELUDE_END
theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (0) ≤ t) (h4 : t ≤ (7/10)) : ZC σ t := by
  rcases le_total t (7/20) with g1 | g1
  · 
    rcases le_total σ (3/4) with g2 | g2
    · 
      rcases le_total t (7/40) with g3 | g3
      · 
        rcases le_total σ (5/8) with g4 | g4
        · 
          rcases le_total t (7/80) with g5 | g5
          · 
            rcases le_total σ (9/16) with g6 | g6
            · 
              exact bx0 σ t h1 g6 h3 g5
            · 
              exact bx1 σ t g6 g4 h3 g5
          · 
            rcases le_total σ (9/16) with g7 | g7
            · 
              exact bx2 σ t h1 g7 g5 g3
            · 
              exact bx3 σ t g7 g4 g5 g3
        · 
          exact bx4 σ t g4 g2 h3 g3
      · 
        rcases le_total σ (5/8) with g8 | g8
        · 
          rcases le_total t (21/80) with g9 | g9
          · 
            rcases le_total σ (9/16) with g10 | g10
            · 
              exact bx5 σ t h1 g10 g3 g9
            · 
              exact bx6 σ t g10 g8 g3 g9
          · 
            rcases le_total σ (9/16) with g11 | g11
            · 
              rcases le_total t (49/160) with g12 | g12
              · 
                exact bx7 σ t h1 g11 g9 g12
              · 
                exact bx8 σ t h1 g11 g12 g1
            · 
              exact bx9 σ t g11 g8 g9 g1
        · 
          exact bx10 σ t g8 g2 g3 g1
    · 
      exact bx11 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (3/4) with g13 | g13
    · 
      rcases le_total t (21/40) with g14 | g14
      · 
        rcases le_total σ (5/8) with g15 | g15
        · 
          rcases le_total t (7/16) with g16 | g16
          · 
            rcases le_total σ (9/16) with g17 | g17
            · 
              rcases le_total t (63/160) with g18 | g18
              · 
                exact bx12 σ t h1 g17 g1 g18
              · 
                rcases le_total σ (17/32) with g19 | g19
                · 
                  exact bx13 σ t h1 g19 g18 g16
                · 
                  exact bx14 σ t g19 g17 g18 g16
            · 
              exact bx15 σ t g17 g15 g1 g16
          · 
            rcases le_total σ (9/16) with g20 | g20
            · 
              rcases le_total t (77/160) with g21 | g21
              · 
                rcases le_total σ (17/32) with g22 | g22
                · 
                  exact bx16 σ t h1 g22 g16 g21
                · 
                  exact bx17 σ t g22 g20 g16 g21
              · 
                rcases le_total σ (17/32) with g23 | g23
                · 
                  exact bx18 σ t h1 g23 g21 g14
                · 
                  exact bx19 σ t g23 g20 g21 g14
            · 
              exact bx20 σ t g20 g15 g16 g14
        · 
          rcases le_total t (7/16) with g24 | g24
          · 
            exact bx21 σ t g15 g13 g1 g24
          · 
            exact bx22 σ t g15 g13 g24 g14
      · 
        rcases le_total σ (5/8) with g25 | g25
        · 
          rcases le_total t (49/80) with g26 | g26
          · 
            rcases le_total σ (9/16) with g27 | g27
            · 
              rcases le_total t (91/160) with g28 | g28
              · 
                rcases le_total σ (17/32) with g29 | g29
                · 
                  exact bx23 σ t h1 g29 g14 g28
                · 
                  exact bx24 σ t g29 g27 g14 g28
              · 
                rcases le_total σ (17/32) with g30 | g30
                · 
                  rcases le_total t (189/320) with g31 | g31
                  · 
                    exact bx25 σ t h1 g30 g28 g31
                  · 
                    exact bx26 σ t h1 g30 g31 g26
                · 
                  exact bx27 σ t g30 g27 g28 g26
            · 
              rcases le_total t (91/160) with g32 | g32
              · 
                exact bx28 σ t g27 g25 g14 g32
              · 
                exact bx29 σ t g27 g25 g32 g26
          · 
            rcases le_total σ (9/16) with g33 | g33
            · 
              rcases le_total t (21/32) with g34 | g34
              · 
                rcases le_total σ (17/32) with g35 | g35
                · 
                  rcases le_total t (203/320) with g36 | g36
                  · 
                    exact bx30 σ t h1 g35 g26 g36
                  · 
                    exact bx31 σ t h1 g35 g36 g34
                · 
                  exact bx32 σ t g35 g33 g26 g34
              · 
                rcases le_total σ (17/32) with g37 | g37
                · 
                  rcases le_total t (217/320) with g38 | g38
                  · 
                    exact bx33 σ t h1 g37 g34 g38
                  · 
                    exact bx34 σ t h1 g37 g38 h4
                · 
                  exact bx35 σ t g37 g33 g34 h4
            · 
              rcases le_total t (21/32) with g39 | g39
              · 
                exact bx36 σ t g33 g25 g26 g39
              · 
                rcases le_total σ (19/32) with g40 | g40
                · 
                  exact bx37 σ t g33 g40 g39 h4
                · 
                  exact bx38 σ t g40 g25 g39 h4
        · 
          rcases le_total t (49/80) with g41 | g41
          · 
            rcases le_total σ (11/16) with g42 | g42
            · 
              exact bx39 σ t g25 g42 g14 g41
            · 
              exact bx40 σ t g42 g13 g14 g41
          · 
            rcases le_total σ (11/16) with g43 | g43
            · 
              exact bx41 σ t g25 g43 g41 h4
            · 
              exact bx42 σ t g43 g13 g41 h4
    · 
      rcases le_total t (21/40) with g44 | g44
      · 
        exact bx43 σ t g13 h2 g1 g44
      · 
        rcases le_total σ (7/8) with g45 | g45
        · 
          exact bx44 σ t g13 g45 g44 h4
        · 
          exact bx45 σ t g45 h2 g44 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re < 1 → |s.im| ≤ (7/10) → riemannZeta s ≠ 0 := by
  intro h1 h2 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le (abs_nonneg _) h3)

end RB_T070
end EM

#print axioms EM.RB_T070.zeta_ne_zero_rect
