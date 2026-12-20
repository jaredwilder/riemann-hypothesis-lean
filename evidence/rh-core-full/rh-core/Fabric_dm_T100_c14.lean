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

-- @@PRELUDE_END

namespace RB_T100_c14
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

theorem logb6 : (1791759469227121/1000000000000000) ≤ Real.log (((6:ℕ)):ℝ) ∧ Real.log (((6:ℕ)):ℝ) ≤ (358351893845789/200000000000000) :=
  log_next 5 (by norm_num) 40 (1609437912433167/1000000000000000) (160943791243499/100000000000000) (1791759469227121/1000000000000000) (358351893845789/200000000000000) logb5.1 logb5.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((12980561/15625000) ≤ Real.cos (1209/2048) ∧ Real.cos (1209/2048) ≤ (8307559041/10000000000)) ∧ ((1113273781/2000000000) ≤ Real.sin (1209/2048) ∧ Real.sin (1209/2048) ≤ (2783184453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((741722903/1250000000) ≤ Real.cos (479/512) ∧ Real.cos (479/512) ≤ (237351329/400000000)) ∧ ((4024618511/5000000000) ≤ Real.sin (479/512) ∧ Real.sin (479/512) ≤ (8049237023/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1901553721/5000000000) ≤ Real.cos (1209/1024) ∧ Real.cos (1209/1024) ≤ (3803107443/10000000000)) ∧ ((578036729/625000000) ≤ Real.sin (1209/1024) ∧ Real.sin (1209/1024) ≤ (1849717533/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1988563807/10000000000) ≤ Real.cos (2807/2048) ∧ Real.cos (2807/2048) ≤ (62142619/312500000)) ∧ ((9800286423/10000000000) ≤ Real.sin (2807/2048) ∧ Real.sin (2807/2048) ≤ (1225035803/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((22451159/500000000) ≤ Real.cos (3125/2048) ∧ Real.cos (3125/2048) ≤ (449023181/10000000000)) ∧ ((4994956911/5000000000) ≤ Real.sin (3125/2048) ∧ Real.sin (3125/2048) ≤ (9989913823/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp15 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp16 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((2061821473/2500000000) ≤ Real.cos (1231/2048) ∧ Real.cos (1231/2048) ≤ (8247285893/10000000000)) ∧ ((706910923/1250000000) ≤ Real.sin (1231/2048) ∧ Real.sin (1231/2048) ≤ (1131057477/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((289768161/500000000) ≤ Real.cos (1951/2048) ∧ Real.cos (1951/2048) ≤ (5795363221/10000000000)) ∧ ((8149464101/10000000000) ≤ Real.sin (1951/2048) ∧ Real.sin (1951/2048) ≤ (4074732051/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((90088623/250000000) ≤ Real.cos (1231/1024) ∧ Real.cos (1231/1024) ≤ (3603544921/10000000000)) ∧ ((9328154373/10000000000) ≤ Real.sin (1231/1024) ∧ Real.sin (1231/1024) ≤ (4664077187/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((87196119/500000000) ≤ Real.cos (1429/1024) ∧ Real.cos (1429/1024) ≤ (1743922381/10000000000)) ∧ ((2461690663/2500000000) ≤ Real.sin (1429/1024) ∧ Real.sin (1429/1024) ≤ (9846762653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((8542279/500000000) ≤ Real.cos (1591/1024) ∧ Real.cos (1591/1024) ≤ (170845581/10000000000)) ∧ ((4999270241/5000000000) ≤ Real.sin (1591/1024) ∧ Real.sin (1591/1024) ≤ (9998540483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (27/32) ≤ t) (h4 : t ≤ (55/64)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/32) ≤ t ∧ t ≤ (55/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (153313/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (156191/262144) := imul_nn (153313/262144) (156191/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1209/2048) (1439/262144) (by norm_num) hx2
  have hc2 : (827687813/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1667622957/2000000000) := cos_encl2 _ (1209/2048) (isub (827687813/1000000000) (1667622957/2000000000) (imul_nn (4153716937/5000000000) (8307559041/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-954867/312500000) (954867/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1104136389/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1402993/2500000) := sin_encl2 _ (1209/2048) (iadd (1104136389/2000000000) (1402993/2500000) (imul_nn (5566285039/10000000000) (2783184453/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22801547/5000000000) (22801547/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1157918221/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5895938897/10000000000) := imul_nn (1157918221/2000000000) (5895938897/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3861660227/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3968264393/10000000000) := imul_nn (3861660227/10000000000) (3968264393/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3157918221/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15895938897/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3861660227/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3968264393/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (971981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (990003/1048576) := imul_nn (971981/1048576) (990003/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (479/512) (9011/1048576) (by norm_num) hx3
  have hc3 : (234575701/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6002954821/10000000000) := cos_encl2 _ (479/512) (isub (234575701/400000000) (6002954821/10000000000) (imul_nn (5933564121/10000000000) (237351329/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17292899/2500000000) (17292899/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (249935859/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8100229341/10000000000) := sin_encl2 _ (479/512) (iadd (249935859/312500000) (8100229341/10000000000) (imul_nn (4024469903/5000000000) (8049237023/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25496159/5000000000) (25496159/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (832045899/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1732904297/5000000000) := imul_nn (832045899/2500000000) (1732904297/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4539027277/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1169167739/2500000000) := imul_nn (4539027277/10000000000) (1169167739/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (19117774701/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19361747491/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (525042969/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8644935349/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (153313/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (156191/131072) := imul_nn (153313/131072) (156191/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1209/1024) (1439/131072) (by norm_num) hx4
  have hc4 : (1850670393/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3904644901/10000000000) := cos_encl2 _ (1209/1024) (isub (1850670393/5000000000) (3904644901/10000000000) (imul_nn (950719561/2500000000) (3803107443/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-50768729/5000000000) (50768729/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4603138559/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2322585209/2500000000) := sin_encl2 _ (1209/1024) (iadd (4603138559/5000000000) (2322585209/2500000000) (imul_nn (9248030289/10000000000) (1849717533/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41753171/10000000000) (41753171/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (905506903/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (488080729/2500000000) := imul_nn (905506903/5000000000) (488080729/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4504501459/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2322585763/5000000000) := imul_nn (4504501459/10000000000) (2322585763/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (20928788507/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21314070407/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12905188963/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (21264171/16000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1423927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1450441/1048576) := imul_nn (1423927/1048576) (1450441/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2807/2048) (13257/1048576) (by norm_num) hx5
  have hc5 : (74580049/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1056233731/5000000000) := cos_encl2 _ (2807/2048) (isub (74580049/400000000) (1056233731/5000000000) (imul_nn (1988404879/10000000000) (62142619/312500000) pt9.1 hd5.1 (by norm_num)) (imul_px (-61951827/5000000000) (61951827/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9774362039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9825427559/10000000000) := sin_encl2 _ (2807/2048) (iadd (9774362039/10000000000) (9825427559/10000000000) (imul_nn (4899751587/5000000000) (1225035803/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-5028227/2000000000) (5028227/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (101640347/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (118090567/1250000000) := imul_nn (101640347/1250000000) (118090567/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (2131335793/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4394066491/10000000000) := imul_nn (2131335793/5000000000) (4394066491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (21741911283/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (22258794943/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17167860549/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8842086683/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (792617/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (807383/524288) := imul_nn (792617/524288) (807383/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3125/2048) (7383/524288) (by norm_num) hx6
  have hc6 : (154150571/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (294850349/5000000000) := cos_encl2 _ (3125/2048) (isub (154150571/5000000000) (294850349/5000000000) (imul_nn (448978659/10000000000) (449023181/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-140677517/10000000000) (140677517/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9982600189/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2499059237/2500000000) := sin_encl2 _ (3125/2048) (iadd (9982600189/10000000000) (2499059237/2500000000) (imul_nn (4994461657/5000000000) (9989913823/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-10117/16000000) (10117/16000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (61194269/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (240744381/10000000000) := imul_nn (61194269/5000000000) (240744381/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3962865129/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (2040473993/5000000000) := imul_nn (3962865129/10000000000) (2040473993/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (21864299821/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5624884831/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10565362839/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2720640169/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-5624884831/5000000000) (-423620809/400000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1782904979/1000000000) (9352200581/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (183582807/2500000000) (722233143/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1828402839/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9558347223/10000000000) := iadd (1828402839/2500000000) (9558347223/10000000000) (iadd (25700313/39062500) (8113880937/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18448002973/10000000000) (19335541607/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2720640169/2500000000) (-40940781/40000000) hM hI6 (by norm_num)
  have f3 := icmul (11888595387/5000000000) (6121421979/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4197510307/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6440911509/10000000000) := isub (4197510307/10000000000) (6440911509/10000000000) (isub (28683198223/10000000000) (30218102283/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1828402839/2500000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4197510307/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (55/64) (856159/2097152) (1828402839/2500000000) (4197510307/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (27/32) ≤ t) (h4 : t ≤ (55/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/32) ≤ t ∧ t ≤ (55/64) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (153313/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (156191/262144) := imul_nn (153313/262144) (156191/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1209/2048) (1439/262144) (by norm_num) hx2
  have hc2 : (827687813/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1667622957/2000000000) := cos_encl2 _ (1209/2048) (isub (827687813/1000000000) (1667622957/2000000000) (imul_nn (4153716937/5000000000) (8307559041/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-954867/312500000) (954867/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1104136389/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1402993/2500000) := sin_encl2 _ (1209/2048) (iadd (1104136389/2000000000) (1402993/2500000) (imul_nn (5566285039/10000000000) (2783184453/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22801547/5000000000) (22801547/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5727225481/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5832428001/10000000000) := imul_nn (5727225481/10000000000) (5832428001/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (955015581/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (785103671/2000000000) := imul_nn (955015581/2500000000) (785103671/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (15727225481/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15832428001/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (955015581/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (785103671/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (971981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (990003/1048576) := imul_nn (971981/1048576) (990003/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (479/512) (9011/1048576) (by norm_num) hx3
  have hc3 : (234575701/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6002954821/10000000000) := cos_encl2 _ (479/512) (isub (234575701/400000000) (6002954821/10000000000) (imul_nn (5933564121/10000000000) (237351329/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17292899/2500000000) (17292899/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (249935859/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8100229341/10000000000) := sin_encl2 _ (479/512) (iadd (249935859/312500000) (8100229341/10000000000) (imul_nn (4024469903/5000000000) (8049237023/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25496159/5000000000) (25496159/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3271540173/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3406822817/10000000000) := imul_nn (3271540173/10000000000) (3406822817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4461776117/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (45970771/100000000) := imul_nn (4461776117/10000000000) (45970771/100000000) hp3 hs3 (by norm_num)
  have hS3 : (9499382827/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9619625409/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8281838441/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1704519091/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (153313/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (156191/131072) := imul_nn (153313/131072) (156191/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1209/1024) (1439/131072) (by norm_num) hx4
  have hc4 : (1850670393/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3904644901/10000000000) := cos_encl2 _ (1209/1024) (isub (1850670393/5000000000) (3904644901/10000000000) (imul_nn (950719561/2500000000) (3803107443/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-50768729/5000000000) (50768729/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4603138559/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2322585209/2500000000) := sin_encl2 _ (1209/1024) (iadd (4603138559/5000000000) (2322585209/2500000000) (imul_nn (9248030289/10000000000) (1849717533/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41753171/10000000000) (41753171/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1772207479/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (382097761/2000000000) := imul_nn (1772207479/10000000000) (382097761/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4407979191/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4545635419/10000000000) := imul_nn (4407979191/10000000000) (4545635419/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (20770973133/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (21149739623/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (396556801/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6534115437/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (1423927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1450441/1048576) := imul_nn (1423927/1048576) (1450441/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2807/2048) (13257/1048576) (by norm_num) hx5
  have hc5 : (74580049/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1056233731/5000000000) := cos_encl2 _ (2807/2048) (isub (74580049/400000000) (1056233731/5000000000) (imul_nn (1988404879/10000000000) (62142619/312500000) pt9.1 hd5.1 (by norm_num)) (imul_px (-61951827/5000000000) (61951827/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9774362039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9825427559/10000000000) := sin_encl2 _ (2807/2048) (iadd (9774362039/10000000000) (9825427559/10000000000) (imul_nn (4899751587/5000000000) (1225035803/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-5028227/2000000000) (5028227/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (792929699/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (230315829/2500000000) := imul_nn (792929699/10000000000) (230315829/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2078406239/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4284944567/10000000000) := imul_nn (2078406239/5000000000) (4284944567/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1347743927/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (22071002939/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1684663011/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17353175441/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-10690642049/10000000000) (-2527019863/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (2842868831/2000000000) (2982577029/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (792929699/2000000000) (230315829/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7488350601/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9411122273/10000000000) := iadd (7488350601/10000000000) (9411122273/10000000000) (iadd (1761851053/5000000000) (4804805693/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9097271507/5000000000) (18967268151/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1681088871/2000000000) (-987107233/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (2078406239/1000000000) (4284944567/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4666678043/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1647162529/2500000000) := isub (4666678043/10000000000) (1647162529/2500000000) (isub (13045700439/5000000000) (13686356253/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7488350601/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4666678043/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (33/64) (17/32) (55/64) (7316673/16777216) (7488350601/10000000000) (4666678043/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (55/64) ≤ t) (h4 : t ≤ (7/8)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (7/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (312289/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (317983/524288) := imul_nn (312289/524288) (317983/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1231/2048) (2847/524288) (by norm_num) hx2
  have hc2 : (513528427/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8277995357/10000000000) := cos_encl2 _ (1231/2048) (isub (513528427/625000000) (8277995357/10000000000) (imul_nn (1030895537/1250000000) (8247285893/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-3838683/1250000000) (3838683/1250000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2805209707/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (228002879/400000000) := sin_encl2 _ (1231/2048) (iadd (2805209707/5000000000) (228002879/400000000) (imul_nn (1413801001/2500000000) (1131057477/2000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4478459/1000000000) (4478459/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5747325629/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (91459813/156250000) := imul_nn (5747325629/10000000000) (91459813/156250000) hp2 hc2 (by norm_num)
  have hi2 : (490553833/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2015280249/5000000000) := imul_nn (490553833/1250000000) (2015280249/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (15747325629/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (247709813/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (490553833/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2015280249/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (494921/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (503991/524288) := imul_nn (494921/524288) (503991/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1951/2048) (4535/524288) (by norm_num) hx3
  have hc3 : (5724654969/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1466463667/2500000000) := cos_encl2 _ (1951/2048) (isub (5724654969/10000000000) (1466463667/2500000000) (imul_nn (362196651/625000000) (5795363221/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-70491447/10000000000) (70491447/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8099030347/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4099796493/5000000000) := sin_encl2 _ (1951/2048) (iadd (8099030347/10000000000) (4099796493/5000000000) (imul_nn (8149159231/10000000000) (4074732051/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-12532221/2500000000) (12532221/2500000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3248879177/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (10583293/31250000) := imul_nn (3248879177/10000000000) (10583293/31250000) hp3 hc3 (by norm_num)
  have hi3 : (4596394227/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4734038599/10000000000) := imul_nn (4596394227/10000000000) (4734038599/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9498102403/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (150313139/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8520824891/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8764599097/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1249157/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1271931/1048576) := imul_nn (1249157/1048576) (1271931/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1231/1024) (11387/1048576) (by norm_num) hx4
  have hc4 : (700406689/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (740968783/2000000000) := cos_encl2 _ (1231/1024) (isub (700406689/2000000000) (740968783/2000000000) (imul_nn (3603332439/10000000000) (3603544921/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-50649497/5000000000) (50649497/5000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4644235843/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9367287033/10000000000) := sin_encl2 _ (1231/1024) (iadd (4644235843/5000000000) (9367287033/10000000000) (imul_nn (1865520869/2000000000) (4664077187/5000000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-39132659/10000000000) (39132659/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1713495537/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (289441/1562500) := imul_nn (1713495537/10000000000) (289441/1562500) hp4 hc4 (by norm_num)
  have hi4 : (4544718101/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2341822317/5000000000) := imul_nn (4544718101/10000000000) (2341822317/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (20709700343/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (164785189/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (816596437/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13448243731/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (724963/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (738333/524288) := imul_nn (724963/524288) (738333/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1429/1024) (6685/524288) (by norm_num) hx5
  have hc5 : (202278529/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (934737383/5000000000) := cos_encl2 _ (1429/1024) (isub (202278529/1250000000) (934737383/5000000000) (imul_nn (1743780617/10000000000) (1743922381/10000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-25110477/2000000000) (25110477/2000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4911863057/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1973799751/2000000000) := sin_encl2 _ (1429/1024) (iadd (4911863057/5000000000) (1973799751/2000000000) (imul_nn (1230745277/1250000000) (9846762653/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-11118051/5000000000) (11118051/5000000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (352860651/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (836054857/10000000000) := imul_nn (352860651/5000000000) (836054857/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (34273597/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (441355213/1000000000) := imul_nn (34273597/80000000) (441355213/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (4283084329/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21928559049/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17349742617/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17861795861/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1614421/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1643947/1048576) := imul_nn (1614421/1048576) (1643947/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1591/1024) (14763/1048576) (by norm_num) hx6
  have hc6 : (1878641/625000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (77903993/2500000000) := cos_encl2 _ (1591/1024) (isub (1878641/625000000) (77903993/2500000000) (imul_nn (170828647/10000000000) (170845581/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-140770391/10000000000) (140770391/10000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9995144171/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (5000472917/5000000000) := sin_encl2 _ (1591/1024) (iadd (9995144171/10000000000) (5000472917/5000000000) (imul_nn (4998774761/5000000000) (9998540483/10000000000) pt27.2 hd6.1 (by norm_num)) (imul_px (-2405351/10000000000) (2405351/10000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (11932443/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (12721673/1000000000) := imul_nn (11932443/10000000000) (12721673/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (991961201/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4082870381/10000000000) := imul_nn (991961201/2500000000) (4082870381/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2678419261/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (22055775779/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21317587421/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10972333121/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1102788789/1000000000) (-2594718659/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (18319801689/10000000000) (9600791481/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (35797329/5000000000) (38165019/500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7363508457/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4793004353/5000000000) := iadd (7363508457/10000000000) (4793004353/5000000000) (iadd (7291913799/10000000000) (4411354163/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18414132419/10000000000) (19298803807/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10972333121/10000000000) (-10325706407/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (2975883603/1250000000) (12248611143/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (212130827/500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (808008513/1250000000) := isub (212130827/500000000) (808008513/1250000000) (isub (14369919413/5000000000) (945973029/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7363508457/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (212130827/500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (33/64) (7/8) (856159/2097152) (7363508457/10000000000) (212130827/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (55/64) ≤ t) (h4 : t ≤ (7/8)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (7/8) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (312289/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (317983/524288) := imul_nn (312289/524288) (317983/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1231/2048) (2847/524288) (by norm_num) hx2
  have hc2 : (513528427/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8277995357/10000000000) := cos_encl2 _ (1231/2048) (isub (513528427/625000000) (8277995357/10000000000) (imul_nn (1030895537/1250000000) (8247285893/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-3838683/1250000000) (3838683/1250000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2805209707/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (228002879/400000000) := sin_encl2 _ (1231/2048) (iadd (2805209707/5000000000) (228002879/400000000) (imul_nn (1413801001/2500000000) (1131057477/2000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4478459/1000000000) (4478459/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (568541529/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2895187531/5000000000) := imul_nn (568541529/1000000000) (2895187531/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (970539149/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (249196463/625000000) := imul_nn (970539149/2500000000) (249196463/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1568541529/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7895187531/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (970539149/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (249196463/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (494921/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (503991/524288) := imul_nn (494921/524288) (503991/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1951/2048) (4535/524288) (by norm_num) hx3
  have hc3 : (5724654969/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1466463667/2500000000) := cos_encl2 _ (1951/2048) (isub (5724654969/10000000000) (1466463667/2500000000) (imul_nn (362196651/625000000) (5795363221/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-70491447/10000000000) (70491447/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8099030347/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4099796493/5000000000) := sin_encl2 _ (1951/2048) (iadd (8099030347/10000000000) (4099796493/5000000000) (imul_nn (8149159231/10000000000) (4074732051/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-12532221/2500000000) (12532221/2500000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3193585461/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3329015147/10000000000) := imul_nn (3193585461/10000000000) (3329015147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4518166721/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (145420887/312500000) := imul_nn (4518166721/10000000000) (145420887/312500000) hp3 hs3 (by norm_num)
  have hS3 : (18879000751/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19119390209/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8400323317/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (540038237/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (1249157/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1271931/1048576) := imul_nn (1249157/1048576) (1271931/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1231/1024) (11387/1048576) (by norm_num) hx4
  have hc4 : (700406689/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (740968783/2000000000) := cos_encl2 _ (1231/1024) (isub (700406689/2000000000) (740968783/2000000000) (imul_nn (3603332439/10000000000) (3603544921/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-50649497/5000000000) (50649497/5000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4644235843/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9367287033/10000000000) := sin_encl2 _ (1231/1024) (iadd (4644235843/5000000000) (9367287033/10000000000) (imul_nn (1865520869/2000000000) (4664077187/5000000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-39132659/10000000000) (39132659/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1676778827/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1812728943/10000000000) := imul_nn (1676778827/10000000000) (1812728943/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (555916759/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (458328413/1000000000) := imul_nn (555916759/1250000000) (458328413/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (10277889789/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1308257447/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12847657389/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6611947961/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (724963/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (738333/524288) := imul_nn (724963/524288) (738333/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1429/1024) (6685/524288) (by norm_num) hx5
  have hc5 : (202278529/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (934737383/5000000000) := cos_encl2 _ (1429/1024) (isub (202278529/1250000000) (934737383/5000000000) (imul_nn (1743780617/10000000000) (1743922381/10000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-25110477/2000000000) (25110477/2000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4911863057/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1973799751/2000000000) := sin_encl2 _ (1429/1024) (iadd (4911863057/5000000000) (1973799751/2000000000) (imul_nn (1230745277/1250000000) (9846762653/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-11118051/5000000000) (11118051/5000000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (86024429/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (203823083/2500000000) := imul_nn (86024429/1250000000) (203823083/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (4177805889/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4303946301/10000000000) := imul_nn (4177805889/10000000000) (4303946301/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2124397501/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5436852871/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8512731639/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17527842223/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-5266951219/5000000000) (-1991622657/2000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (457226797/312500000) (7668430973/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (86024429/250000000) (203823083/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3769166113/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9455210321/10000000000) := iadd (3769166113/5000000000) (9455210321/10000000000) (iadd (2048677533/5000000000) (5378748661/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (570516907/312500000) (19028985049/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-8490048577/10000000000) (-7980685911/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (4177805889/2000000000) (4303946301/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (471749543/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6630004181/10000000000) := isub (471749543/1000000000) (6630004181/10000000000) (isub (5247445387/2000000000) (13759516813/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3769166113/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (471749543/1000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (33/64) (17/32) (7/8) (7316673/16777216) (3769166113/5000000000) (471749543/1000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/32) ≤ t) (h4 : t ≤ (55/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/32) ≤ t ∧ t ≤ (55/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (153313/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (156191/262144) := imul_nn (153313/262144) (156191/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1209/2048) (1439/262144) (by norm_num) hx2
  have hc2 : (827687813/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1667622957/2000000000) := cos_encl2 _ (1209/2048) (isub (827687813/1000000000) (1667622957/2000000000) (imul_nn (4153716937/5000000000) (8307559041/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-954867/312500000) (954867/312500000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1104136389/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1402993/2500000) := sin_encl2 _ (1209/2048) (iadd (1104136389/2000000000) (1402993/2500000) (imul_nn (5566285039/10000000000) (2783184453/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-22801547/5000000000) (22801547/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5604502621/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5769600963/10000000000) := imul_nn (5604502621/10000000000) (5769600963/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1869103057/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (970808147/2500000000) := imul_nn (1869103057/5000000000) (970808147/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15604502621/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15769600963/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1869103057/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (970808147/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp30 rp31 h1 h2
  have hx3 : (971981/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (990003/1048576) := imul_nn (971981/1048576) (990003/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (479/512) (9011/1048576) (by norm_num) hx3
  have hc3 : (234575701/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (6002954821/10000000000) := cos_encl2 _ (479/512) (isub (234575701/400000000) (6002954821/10000000000) (imul_nn (5933564121/10000000000) (237351329/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17292899/2500000000) (17292899/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (249935859/312500000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8100229341/10000000000) := sin_encl2 _ (479/512) (iadd (249935859/312500000) (8100229341/10000000000) (imul_nn (4024469903/5000000000) (8049237023/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-25496159/5000000000) (25496159/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1580564517/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1674420519/5000000000) := imul_nn (1580564517/5000000000) (1674420519/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4311195731/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4518838013/10000000000) := imul_nn (4311195731/10000000000) (4518838013/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3753126331/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (19118442001/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1609880369/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8402070601/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp32 rp33 h1 h2
  have hx4 : (153313/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (156191/131072) := imul_nn (153313/131072) (156191/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1209/1024) (1439/131072) (by norm_num) hx4
  have hc4 : (1850670393/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3904644901/10000000000) := cos_encl2 _ (1209/1024) (isub (1850670393/5000000000) (3904644901/10000000000) (imul_nn (950719561/2500000000) (3803107443/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-50768729/5000000000) (50768729/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4603138559/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2322585209/2500000000) := sin_encl2 _ (1209/1024) (iadd (4603138559/5000000000) (2322585209/2500000000) (imul_nn (9248030289/10000000000) (1849717533/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-41753171/10000000000) (41753171/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1697071691/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (467387739/2500000000) := imul_nn (1697071691/10000000000) (467387739/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1055273831/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2224115897/5000000000) := imul_nn (1055273831/2500000000) (2224115897/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (10231351673/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20987992957/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12270497169/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2570060479/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5 : (1423927/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1450441/1048576) := imul_nn (1423927/1048576) (1450441/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2807/2048) (13257/1048576) (by norm_num) hx5
  have hc5 : (74580049/400000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (1056233731/5000000000) := cos_encl2 _ (2807/2048) (isub (74580049/400000000) (1056233731/5000000000) (imul_nn (1988404879/10000000000) (62142619/312500000) pt9.1 hd5.1 (by norm_num)) (imul_px (-61951827/5000000000) (61951827/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9774362039/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9825427559/10000000000) := sin_encl2 _ (2807/2048) (iadd (9774362039/10000000000) (9825427559/10000000000) (imul_nn (4899751587/5000000000) (1225035803/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-5028227/2000000000) (5028227/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (377017809/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (112298087/1250000000) := imul_nn (377017809/5000000000) (112298087/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (3952916213/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1044633101/2500000000) := imul_nn (3952916213/10000000000) (1044633101/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (5304184741/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (21886377653/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8111706691/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17028834799/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-410369581/400000000) (-290072603/312500000) hM hS5 (by norm_num)
  have e2 := imul_nn (13688505041/10000000000) (7317077453/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (377017809/1000000000) (112298087/250000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (3599721803/5000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (984375509/1000000000) := iadd (3599721803/5000000000) (984375509/1000000000) (iadd (857316379/2500000000) (535183161/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35803247/20000000) (4702151449/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7982266313/10000000000) (-3548871677/5000000000) hM hI5 (by norm_num)
  have f3 := icmul (3952916213/2000000000) (1044633101/500000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2053352417/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1756572761/2500000000) := isub (2053352417/5000000000) (1756572761/2500000000) (isub (12499683427/5000000000) (26790872109/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3599721803/5000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2053352417/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (55/64) (7134971/16777216) (3599721803/5000000000) (2053352417/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (55/64) ≤ t) (h4 : t ≤ (7/8)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (55/64) ≤ t ∧ t ≤ (7/8) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2 : (312289/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (317983/524288) := imul_nn (312289/524288) (317983/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1231/2048) (2847/524288) (by norm_num) hx2
  have hc2 : (513528427/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8277995357/10000000000) := cos_encl2 _ (1231/2048) (isub (513528427/625000000) (8277995357/10000000000) (imul_nn (1030895537/1250000000) (8247285893/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-3838683/1250000000) (3838683/1250000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2805209707/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (228002879/400000000) := sin_encl2 _ (1231/2048) (iadd (2805209707/5000000000) (228002879/400000000) (imul_nn (1413801001/2500000000) (1131057477/2000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-4478459/1000000000) (4478459/1000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2781794169/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5728001019/10000000000) := imul_nn (2781794169/5000000000) (5728001019/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3798969831/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (788838763/2000000000) := imul_nn (3798969831/10000000000) (788838763/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7781794169/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15728001019/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3798969831/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (788838763/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp30 rp31 h1 h2
  have hx3 : (494921/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (503991/524288) := imul_nn (494921/524288) (503991/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1951/2048) (4535/524288) (by norm_num) hx3
  have hc3 : (5724654969/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1466463667/2500000000) := cos_encl2 _ (1951/2048) (isub (5724654969/10000000000) (1466463667/2500000000) (imul_nn (362196651/625000000) (5795363221/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-70491447/10000000000) (70491447/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8099030347/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4099796493/5000000000) := sin_encl2 _ (1951/2048) (iadd (8099030347/10000000000) (4099796493/5000000000) (imul_nn (8149159231/10000000000) (4074732051/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-12532221/2500000000) (12532221/2500000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1542902607/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3272357601/10000000000) := imul_nn (1542902607/5000000000) (3272357601/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4365683209/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1143567389/2500000000) := imul_nn (4365683209/10000000000) (1143567389/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1165587097/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (950017931/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (102058163/125000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8518463371/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp32 rp33 h1 h2
  have hx4 : (1249157/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1271931/1048576) := imul_nn (1249157/1048576) (1271931/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1231/1024) (11387/1048576) (by norm_num) hx4
  have hc4 : (700406689/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (740968783/2000000000) := cos_encl2 _ (1231/1024) (isub (700406689/2000000000) (740968783/2000000000) (imul_nn (3603332439/10000000000) (3603544921/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-50649497/5000000000) (50649497/5000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4644235843/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9367287033/10000000000) := sin_encl2 _ (1231/1024) (iadd (4644235843/5000000000) (9367287033/10000000000) (imul_nn (1865520869/2000000000) (4664077187/5000000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-39132659/10000000000) (39132659/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (802844451/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1773885887/10000000000) := imul_nn (802844451/5000000000) (1773885887/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4258781687/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (448507377/1000000000) := imul_nn (4258781687/10000000000) (448507377/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (10127541227/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20774244507/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12423434727/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13003537141/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp34 rp35 h1 h2
  have hx5 : (724963/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (738333/524288) := imul_nn (724963/524288) (738333/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1429/1024) (6685/524288) (by norm_num) hx5
  have hc5 : (202278529/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (934737383/5000000000) := cos_encl2 _ (1429/1024) (isub (202278529/1250000000) (934737383/5000000000) (imul_nn (1743780617/10000000000) (1743922381/10000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-25110477/2000000000) (25110477/2000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4911863057/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1973799751/2000000000) := sin_encl2 _ (1429/1024) (iadd (4911863057/5000000000) (1973799751/2000000000) (imul_nn (1230745277/1250000000) (9846762653/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-11118051/5000000000) (11118051/5000000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (327219341/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (795045391/10000000000) := imul_nn (327219341/5000000000) (795045391/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1986439937/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4197062249/10000000000) := imul_nn (1986439937/5000000000) (4197062249/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1306845071/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10784644949/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16396314601/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1720059939/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-63191279/62500000) (-9147915497/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (704529143/500000000) (15050524467/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (327219341/1000000000) (795045391/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (725217163/1000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (395113437/400000000) := iadd (725217163/1000000000) (395113437/400000000) (iadd (198998911/500000000) (590260897/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8984559863/5000000000) (18873128661/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1612556193/2000000000) (-7173387637/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1986439937/1000000000) (4197062249/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (2078598059/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (441969391/625000000) := isub (2078598059/5000000000) (441969391/625000000) (isub (25142507363/10000000000) (13467954813/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (725217163/1000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2078598059/5000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (17/32) (9/16) (7/8) (7134971/16777216) (725217163/1000000000) (2078598059/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/32) ≤ t) (h4 : t ≤ (7/8)) : ZC σ t := by
  rcases le_total σ (17/32) with g1 | g1
  · 
    rcases le_total t (55/64) with g2 | g2
    · 
      rcases le_total σ (33/64) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (33/64) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (55/64) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (9/16) → (27/32) ≤ |s.im| → |s.im| ≤ (7/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c14
end EM

#print axioms EM.RB_T100_c14.zeta_ne_zero_rect
