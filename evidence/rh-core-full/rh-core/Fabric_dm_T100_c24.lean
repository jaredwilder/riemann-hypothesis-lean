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

namespace RB_T100_c24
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

theorem logb7 : (1945910149054379/1000000000000000) ≤ Real.log (((7:ℕ)):ℝ) ∧ Real.log (((7:ℕ)):ℝ) ≤ (486477537264051/250000000000000) :=
  log_next 6 (by norm_num) 40 (1791759469227121/1000000000000000) (358351893845789/200000000000000) (1945910149054379/1000000000000000) (486477537264051/250000000000000) logb6.1 logb6.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb8 : (2079441541678901/1000000000000000) ≤ Real.log (((8:ℕ)):ℝ) ∧ Real.log (((8:ℕ)):ℝ) ≤ (2079441541680727/1000000000000000) :=
  log_next 7 (by norm_num) 40 (1945910149054379/1000000000000000) (486477537264051/250000000000000) (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) logb7.1 logb7.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((1949018233/2500000000) ≤ Real.cos (693/1024) ∧ Real.cos (693/1024) ≤ (7796072933/10000000000)) ∧ ((626268687/1000000000) ≤ Real.sin (693/1024) ∧ Real.sin (693/1024) ≤ (6262686871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((955413367/2000000000) ≤ Real.cos (2197/2048) ∧ Real.cos (2197/2048) ≤ (1194266709/2500000000)) ∧ ((8785193933/10000000000) ≤ Real.sin (2197/2048) ∧ Real.sin (2197/2048) ≤ (4392596967/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((537745593/2500000000) ≤ Real.cos (2773/2048) ∧ Real.cos (2773/2048) ≤ (2150982373/10000000000)) ∧ ((4882962083/5000000000) ≤ Real.sin (2773/2048) ∧ Real.sin (2773/2048) ≤ (9765924167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1226271/1250000000) ≤ Real.cos (3219/2048) ∧ Real.cos (3219/2048) ≤ (-9810167/10000000000)) ∧ ((2499998797/2500000000) ≤ Real.sin (3219/2048) ∧ Real.sin (3219/2048) ≤ (9999995189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1782460557/10000000000) ≤ Real.cos (7/4) ∧ Real.cos (7/4) ≤ (-445615139/2500000000)) ∧ ((2459964867/2500000000) ≤ Real.sin (7/4) ∧ Real.sin (7/4) ≤ (9839859469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-3236591907/10000000000) ≤ Real.cos (973/512) ∧ Real.cos (973/512) ≤ (-1618295953/5000000000)) ∧ ((1892347461/2000000000) ≤ Real.sin (973/512) ∧ Real.sin (973/512) ≤ (4730868653/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4439170961/10000000000) ≤ Real.cos (4159/2048) ∧ Real.cos (4159/2048) ≤ (-55489637/125000000)) ∧ ((8960678611/10000000000) ≤ Real.sin (4159/2048) ∧ Real.sin (4159/2048) ≤ (2240169653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt29 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((72825541/156250000) ≤ Real.cos (139/128) ∧ Real.cos (139/128) ≤ (37286677/80000000)) ∧ ((2211851891/2500000000) ≤ Real.sin (139/128) ∧ Real.sin (139/128) ≤ (1769481513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((996674433/5000000000) ≤ Real.cos (1403/1024) ∧ Real.cos (1403/1024) ≤ (1993348867/10000000000)) ∧ ((2449828569/2500000000) ≤ Real.sin (1403/1024) ∧ Real.sin (1403/1024) ≤ (9799314277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-50056619/2500000000) ≤ Real.cos (1629/1024) ∧ Real.cos (1629/1024) ≤ (-8009059/400000000)) ∧ ((4998997633/5000000000) ≤ Real.sin (1629/1024) ∧ Real.sin (1629/1024) ≤ (9997995267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-994325559/5000000000) ≤ Real.cos (3627/2048) ∧ Real.cos (3627/2048) ≤ (-1988651117/10000000000)) ∧ ((9800268707/10000000000) ≤ Real.sin (3627/2048) ∧ Real.sin (3627/2048) ≤ (2450067177/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((7709724317/10000000000) ≤ Real.cos (707/1024) ∧ Real.cos (707/1024) ≤ (3854862159/5000000000)) ∧ ((3184342591/5000000000) ≤ Real.sin (707/1024) ∧ Real.sin (707/1024) ≤ (6368685183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((9174469/20000000) ≤ Real.cos (2241/2048) ∧ Real.cos (2241/2048) ≤ (4587234501/10000000000)) ∧ ((8885790883/10000000000) ≤ Real.sin (2241/2048) ∧ Real.sin (2241/2048) ≤ (2221447721/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((1887969809/10000000000) ≤ Real.cos (707/512) ∧ Real.cos (707/512) ≤ (188796981/1000000000)) ∧ ((9820161403/10000000000) ≤ Real.sin (707/512) ∧ Real.sin (707/512) ≤ (2455040351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((-10070449/312500000) ≤ Real.cos (3283/2048) ∧ Real.cos (3283/2048) ≤ (-322254367/10000000000)) ∧ ((9994806257/10000000000) ≤ Real.sin (3283/2048) ∧ Real.sin (3283/2048) ≤ (4997403129/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((-132653071/625000000) ≤ Real.cos (3655/2048) ∧ Real.cos (3655/2048) ≤ (-424489827/2000000000)) ∧ ((1954433009/2000000000) ≤ Real.sin (3655/2048) ∧ Real.sin (3655/2048) ≤ (4886082523/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((7728349461/10000000000) ≤ Real.cos (11/16) ∧ Real.cos (11/16) ≤ (3864174731/5000000000)) ∧ ((15865177/25000000) ≤ Real.sin (11/16) ∧ Real.sin (11/16) ≤ (6346070801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((2313119483/5000000000) ≤ Real.cos (279/256) ∧ Real.cos (279/256) ≤ (4626238967/10000000000)) ∧ ((4432773201/5000000000) ≤ Real.sin (279/256) ∧ Real.sin (279/256) ≤ (8865546403/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((1940687331/10000000000) ≤ Real.cos (2817/2048) ∧ Real.cos (2817/2048) ≤ (485171833/2500000000)) ∧ ((490493967/500000000) ≤ Real.sin (2817/2048) ∧ Real.sin (2817/2048) ≤ (9809879341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-64701177/2500000000) ≤ Real.cos (1635/1024) ∧ Real.cos (1635/1024) ≤ (-258804707/10000000000)) ∧ ((1999330089/2000000000) ≤ Real.sin (1635/1024) ∧ Real.sin (1635/1024) ≤ (4998325223/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-513899539/2500000000) ≤ Real.cos (3641/2048) ∧ Real.cos (3641/2048) ≤ (-411119631/2000000000)) ∧ ((1957289107/2000000000) ≤ Real.sin (3641/2048) ∧ Real.sin (3641/2048) ≤ (305826423/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (31/32) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (703803/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715461/1048576) := imul_nn (703803/1048576) (715461/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (693/1024) (5829/1048576) (by norm_num) hx2
  have hc2 : (9701423/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7830887007/10000000000) := cos_encl2 _ (693/1024) (isub (9701423/12500000) (7830887007/10000000000) (imul_nn (3897976237/5000000000) (7796072933/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-17407037/5000000000) (17407037/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6219251987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1576506247/2500000000) := sin_encl2 _ (693/1024) (iadd (6219251987/10000000000) (1576506247/2500000000) (imul_nn (782823763/1250000000) (6262686871/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-43338117/10000000000) (43338117/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2656253699/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5418622121/10000000000) := imul_nn (2656253699/5000000000) (5418622121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4257084527/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2181743043/5000000000) := imul_nn (4257084527/10000000000) (2181743043/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7656253699/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15418622121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4257084527/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2181743043/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1115749/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1115749/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2197/2048) (9115/1048576) (by norm_num) hx3
  have hc3 : (4700518929/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (970686851/2000000000) := cos_encl2 _ (2197/2048) (isub (4700518929/10000000000) (970686851/2000000000) (imul_nn (1194221587/2500000000) (1194266709/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-76367419/10000000000) (76367419/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2185834051/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8826719741/10000000000) := sin_encl2 _ (2197/2048) (iadd (2185834051/2500000000) (8826719741/10000000000) (imul_nn (8784862011/10000000000) (4392596967/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-41525807/10000000000) (41525807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (322203333/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2707563241/10000000000) := imul_nn (322203333/1250000000) (2707563241/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4794589039/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (49241219/100000000) := imul_nn (4794589039/10000000000) (49241219/100000000) hp3 hs3 (by norm_num)
  have hS3 : (8945067031/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9063092681/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4525836783/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4643803993/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (88013/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89459/65536) := imul_nn (88013/65536) (89459/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2773/2048) (723/65536) (by norm_num) hx4
  have hc4 : (102155639/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2258721069/10000000000) := cos_encl2 _ (2773/2048) (isub (102155639/500000000) (2258721069/10000000000) (imul_nn (537712869/2500000000) (2150982373/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-13467337/1250000000) (13467337/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (974160001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (978965403/1000000000) := sin_encl2 _ (2773/2048) (iadd (974160001/1000000000) (978965403/1000000000) (imul_nn (9765329873/10000000000) (9765924167/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-23729863/10000000000) (23729863/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (957283619/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (270369921/2500000000) := imul_nn (957283619/10000000000) (270369921/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (570543279/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4687303843/10000000000) := imul_nn (570543279/1250000000) (4687303843/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18847417681/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9603832523/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6808009899/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13974911829/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661377/1048576) := imul_nn (1634879/1048576) (1661377/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3219/2048) (13249/1048576) (by norm_num) hx5
  have hc5 : (-68081209/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116542867/10000000000) := cos_encl2 _ (3219/2048) (isub (-68081209/5000000000) (116542867/10000000000) (imul_py (-1226271/1250000000) (-9809383/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-505409/40000000) (505409/40000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9999072989/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000119143/10000000000) := sin_encl2 _ (3219/2048) (iadd (9999072989/10000000000) (10000119143/10000000000) (imul_nn (9999196943/10000000000) (9999995189/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-61977/5000000000) (61977/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-57906801/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (49563049/10000000000) := imul_px (-57906801/10000000000) (49563049/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2073386909/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4252824789/10000000000) := imul_nn (2073386909/5000000000) (4252824789/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (117434443/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3851445619/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1110174601/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9113868309/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1820083/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1849933/1048576) := imul_nn (1820083/1048576) (1849933/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (7/4) (14925/1048576) (by norm_num) hx6
  have hc6 : (-76900683/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1642223479/10000000000) := cos_encl2 _ (7/4) (isub (-76900683/400000000) (-1642223479/10000000000) (imul_py (-1782460557/10000000000) (-1782279997/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-70028259/5000000000) (70028259/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4906745951/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9865230281/10000000000) := sin_encl2 _ (7/4) (iadd (4906745951/5000000000) (9865230281/10000000000) (imul_nn (4919431357/5000000000) (9839859469/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-6342703/2500000000) (6342703/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-742125811/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-308212757/5000000000) := imul_px (-742125811/10000000000) (-308212757/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (3683595363/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (952038621/2500000000) := imul_nn (3683595363/10000000000) (952038621/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (18047385069/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (18640802581/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21446388979/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11017945551/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1976671/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2008737/1048576) := imul_nn (1976671/1048576) (2008737/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (973/512) (16033/1048576) (by norm_num) hx7
  have hc7 : (-1690632167/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1545770567/5000000000) := cos_encl2 _ (973/512) (isub (-1690632167/5000000000) (-1545770567/5000000000) (imul_py (-3236591907/10000000000) (-3236213561/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-144672427/10000000000) (144672427/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2352785733/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9511225639/10000000000) := sin_encl2 _ (973/512) (iadd (2352785733/2500000000) (9511225639/10000000000) (imul_nn (1892126253/2000000000) (4730868653/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-49488333/10000000000) (49488333/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1202599289/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1066625267/10000000000) := imul_px (-1202599289/10000000000) (-1066625267/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (811744241/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3382815437/10000000000) := imul_nn (811744241/2500000000) (3382815437/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (842239289/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (8787088657/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (24693365943/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (25418706539/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2112313/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2146503/1048576) := imul_nn (2112313/1048576) (2146503/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4159/2048) (17095/1048576) (by norm_num) hx8
  have hc8 : (-573157183/1250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4292494513/10000000000) := cos_encl2 _ (4159/2048) (isub (-573157183/1250000000) (-4292494513/10000000000) (imul_py (-4439170961/10000000000) (-554822627/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-146086503/10000000000) (146086503/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (88871157/100000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4516525347/5000000000) := sin_encl2 _ (4159/2048) (iadd (88871157/100000000) (4516525347/5000000000) (imul_nn (4479743891/5000000000) (2240169653/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-36186041/5000000000) (36186041/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-759569263/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1376677399/10000000000) := imul_px (-759569263/5000000000) (-1376677399/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (142512603/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (299273387/1000000000) := imul_nn (142512603/500000000) (299273387/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (7662823627/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3239499983/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (27543618003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (28411440409/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-3796289043/5000000000) (-6944433911/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (1334143997/500000000) (27967511653/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-759569263/625000000) (-1376677399/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (3468596823/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (200193171/200000000) := iadd (3468596823/5000000000) (200193171/200000000) (iadd (9545150927/5000000000) (10511538871/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14846720777/10000000000) (15944413979/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3329465673/2500000000) (-12480701907/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (142512603/62500000) (299273387/125000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (846387931/2500000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (6460260191/10000000000) := isub (846387931/2500000000) (6460260191/10000000000) (isub (6831855671/2500000000) (29262276671/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3468596823/5000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (846387931/2500000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (17/32) (35/64) (63/64) (347403/1048576) (3468596823/5000000000) (846387931/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (31/32) ≤ t) (h4 : t ≤ (63/64)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/32) ≤ t ∧ t ≤ (63/64) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (703803/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (715461/1048576) := imul_nn (703803/1048576) (715461/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (693/1024) (5829/1048576) (by norm_num) hx2
  have hc2 : (9701423/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7830887007/10000000000) := cos_encl2 _ (693/1024) (isub (9701423/12500000) (7830887007/10000000000) (imul_nn (3897976237/5000000000) (7796072933/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-17407037/5000000000) (17407037/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6219251987/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1576506247/2500000000) := sin_encl2 _ (693/1024) (iadd (6219251987/10000000000) (1576506247/2500000000) (imul_nn (782823763/1250000000) (6262686871/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-43338117/10000000000) (43338117/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1051056203/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (670031591/1250000000) := imul_nn (1051056203/2000000000) (670031591/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4211227169/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4316482617/10000000000) := imul_nn (4211227169/10000000000) (4316482617/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3051056203/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1920031591/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4211227169/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4316482617/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (1115749/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1133979/1048576) := imul_nn (1115749/1048576) (1133979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2197/2048) (9115/1048576) (by norm_num) hx3
  have hc3 : (4700518929/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (970686851/2000000000) := cos_encl2 _ (2197/2048) (isub (4700518929/10000000000) (970686851/2000000000) (imul_nn (1194221587/2500000000) (1194266709/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-76367419/10000000000) (76367419/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2185834051/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8826719741/10000000000) := sin_encl2 _ (2197/2048) (iadd (2185834051/2500000000) (8826719741/10000000000) (imul_nn (8784862011/10000000000) (4392596967/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-41525807/10000000000) (41525807/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2533757213/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2661482389/10000000000) := imul_nn (2533757213/10000000000) (2661482389/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4712988397/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (968063351/2000000000) := imul_nn (4712988397/10000000000) (968063351/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4447259557/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18021735117/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4462107783/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2289199843/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (88013/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (89459/65536) := imul_nn (88013/65536) (89459/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2773/2048) (723/65536) (by norm_num) hx4
  have hc4 : (102155639/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2258721069/10000000000) := cos_encl2 _ (2773/2048) (isub (102155639/500000000) (2258721069/10000000000) (imul_nn (537712869/2500000000) (2150982373/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-13467337/1250000000) (13467337/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (974160001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (978965403/1000000000) := sin_encl2 _ (2773/2048) (iadd (974160001/1000000000) (978965403/1000000000) (imul_nn (9765329873/10000000000) (9765924167/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-23729863/10000000000) (23729863/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (936771041/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1058305777/10000000000) := imul_nn (936771041/10000000000) (1058305777/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4466541873/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (917372893/2000000000) := imul_nn (4466541873/10000000000) (917372893/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (18725809269/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9540020447/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13390757439/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13743663837/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (1634879/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1661377/1048576) := imul_nn (1634879/1048576) (1661377/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3219/2048) (13249/1048576) (by norm_num) hx5
  have hc5 : (-68081209/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (116542867/10000000000) := cos_encl2 _ (3219/2048) (isub (-68081209/5000000000) (116542867/10000000000) (imul_py (-1226271/1250000000) (-9809383/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-505409/40000000) (505409/40000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9999072989/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000119143/10000000000) := sin_encl2 _ (3219/2048) (iadd (9999072989/10000000000) (10000119143/10000000000) (imul_nn (9999196943/10000000000) (9999995189/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-61977/5000000000) (61977/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-56468751/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (48332207/10000000000) := imul_px (-56468751/10000000000) (48332207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (505474137/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (129600333/312500000) := imul_nn (505474137/1250000000) (129600333/312500000) hp5 hs5 (by norm_num)
  have hS5 : (9334670259/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19128373101/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3486910107/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17890874493/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-4333772031/5000000000) (-2041959119/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1688972083/1000000000) (880566479/500000000) hT hI5 (by norm_num)
  have e3 := icmul (-56468751/2000000000) (48332207/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7939833013/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9685154139/10000000000) := iadd (7939833013/10000000000) (9685154139/10000000000) (iadd (16058939/19531250) (590218319/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9042961813/5000000000) (1176843267/625000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1621360501/2000000000) (-7627615859/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (505474137/250000000) (129600333/62500000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (995497241/2000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6717329297/10000000000) := isub (995497241/2000000000) (6717329297/10000000000) (isub (5142707897/2000000000) (26936294777/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7939833013/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (995497241/2000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (63/64) (3478891/8388608) (7939833013/10000000000) (995497241/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (63/64) ≤ t) (h4 : t ≤ (127/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (127/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (178865/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (180303/262144) := imul_nn (178865/262144) (180303/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (719/262144) (by norm_num) hx2
  have hc2 : (1931609157/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1552234749/2000000000) := cos_encl2 _ (1403/2048) (isub (1931609157/2500000000) (1552234749/2000000000) (imul_nn (3871895311/5000000000) (7743819751/10000000000) pt29.1 hd2.1 (by norm_num)) (imul_px (-8676997/5000000000) (8676997/5000000000) pt29.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (630592057/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3174211681/5000000000) := sin_encl2 _ (1403/2048) (iadd (630592057/1000000000) (3174211681/5000000000) (imul_nn (3163580033/5000000000) (3163591933/5000000000) pt29.2 hd2.1 (by norm_num)) (imul_px (-2654937/1250000000) (2654937/1250000000) pt29.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5288753999/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2685191837/5000000000) := imul_nn (5288753999/10000000000) (2685191837/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4316409263/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4392823857/10000000000) := imul_nn (4316409263/10000000000) (4392823857/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15288753999/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7685191837/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4316409263/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4392823857/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (566989/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (571699/524288) := imul_nn (566989/524288) (571699/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (2355/524288) (by norm_num) hx3
  have hc3 : (924209353/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (587571933/1250000000) := cos_encl2 _ (139/128) (isub (924209353/2000000000) (587571933/1250000000) (imul_nn (1165196901/2500000000) (37286677/80000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-39740839/10000000000) (39740839/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8826382743/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8868343131/10000000000) := sin_encl2 _ (139/128) (iadd (8826382743/10000000000) (8868343131/10000000000) (imul_nn (8847318309/10000000000) (1769481513/2000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-10467783/5000000000) (10467783/5000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2534046461/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (655572151/2500000000) := imul_nn (2534046461/10000000000) (655572151/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1210032331/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4947342151/10000000000) := imul_nn (1210032331/2500000000) (4947342151/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (891140023/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8996336139/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9156538587/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1167520751/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1430921/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1442423/1048576) := imul_nn (1430921/1048576) (1442423/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (5751/1048576) (by norm_num) hx4
  have hc4 : (242446719/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1023547/5000000) := cos_encl2 _ (1403/1024) (isub (242446719/1250000000) (1023547/5000000) (imul_nn (398663777/2000000000) (1993348867/10000000000) pt31.1 hd4.1 (by norm_num)) (imul_px (-53745133/10000000000) (53745133/10000000000) pt31.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9788234207/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9810246961/10000000000) := sin_encl2 _ (1403/1024) (iadd (9788234207/10000000000) (9810246961/10000000000) (imul_nn (9799166891/10000000000) (9799314277/10000000000) pt31.2 hd4.1 (by norm_num)) (imul_px (-2733171/2500000000) (2733171/2500000000) pt31.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (908771263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (490076133/5000000000) := imul_nn (908771263/10000000000) (490076133/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (45861963/100000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (187886551/400000000) := imul_nn (45861963/100000000) (187886551/400000000) hp4 hs4 (by norm_num)
  have hS4 : (18731571723/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (592900767/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13742734887/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14037329783/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (25957/16384) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26171/16384) := imul_nn (25957/16384) (26171/16384) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (107/16384) (by norm_num) hx5
  have hc5 : (-265521001/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-421649/31250000) := cos_encl2 _ (1629/1024) (isub (-265521001/10000000000) (-421649/31250000) (imul_py (-50056619/2500000000) (-40044441/2000000000) pt32.1 hd5.1 (by norm_num)) (imul_px (-2611781/400000000) (2611781/400000000) pt32.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4998237211/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999302899/10000000000) := sin_encl2 _ (1629/1024) (iadd (4998237211/5000000000) (9999302899/10000000000) (imul_nn (4998891027/5000000000) (9997995267/10000000000) pt32.2 hd5.1 (by norm_num)) (imul_nx (-81727/625000000) (81727/625000000) pt32.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-22584017/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-13989161/2500000000) := imul_px (-22584017/2000000000) (-13989161/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (518212019/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4252477659/10000000000) := imul_nn (518212019/1250000000) (4252477659/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9309325819/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (189168679/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17888431039/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9144903721/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1849439/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1864609/1048576) := imul_nn (1849439/1048576) (1864609/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3627/2048) (7585/1048576) (by norm_num) hx6
  have hc6 : (-411908507/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1917707671/10000000000) := cos_encl2 _ (3627/2048) (isub (-411908507/2000000000) (-1917707671/10000000000) (imul_py (-994325559/5000000000) (-124287443/625000000) pt33.1 hd6.1 (by norm_num)) (imul_px (-70891417/10000000000) (70891417/10000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (244640679/250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4907326927/5000000000) := sin_encl2 _ (3627/2048) (iadd (244640679/250000000) (4907326927/5000000000) (imul_nn (4900006153/5000000000) (2450067177/2500000000) pt33.2 hd6.1 (by norm_num)) (imul_nx (-7192573/5000000000) (7192573/5000000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-397510039/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-359915673/5000000000) := imul_px (-397510039/5000000000) (-359915673/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (734627209/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3788631083/10000000000) := imul_nn (734627209/2000000000) (3788631083/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (445590789/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (9098518277/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5390391771/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (883137541/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1705972177/2000000000) (-161526661/200000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10612333799/5000000000) (876238029/400000000) hT hI6 (by norm_num)
  have e3 := icmul (-1192530117/2500000000) (-1079747019/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1584937249/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9510629599/10000000000) := iadd (1584937249/2000000000) (9510629599/10000000000) (iadd (12694806713/10000000000) (553184707/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4386284329/2500000000) (9027436103/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10349268059/10000000000) (-2442521271/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (2203881627/1000000000) (11365893249/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2291717951/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1273064799/2000000000) := isub (2291717951/5000000000) (1273064799/2000000000) (isub (8536007/3125000) (5680828053/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1584937249/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2291717951/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (127/128) (404769/1048576) (1584937249/2000000000) (2291717951/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (127/128) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/128) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (360559/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (360559/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (707/1024) (1425/524288) (by norm_num) hx2
  have hc2 : (1923096483/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309081369/400000000) := cos_encl2 _ (707/1024) (isub (1923096483/2500000000) (309081369/400000000) (imul_nn (7709695839/10000000000) (3854862159/5000000000) pt34.1 hd2.1 (by norm_num)) (imul_px (-17309907/10000000000) (17309907/10000000000) pt34.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1586926711/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6389639997/10000000000) := sin_encl2 _ (707/1024) (iadd (1586926711/2500000000) (6389639997/10000000000) (imul_nn (3184330829/5000000000) (6368685183/10000000000) pt34.2 hd2.1 (by norm_num)) (imul_px (-10477407/5000000000) (10477407/5000000000) pt34.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2632723131/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (267338033/500000000) := imul_nn (2632723131/5000000000) (267338033/500000000) hp2 hc2 (by norm_num)
  have hi2 : (4345012011/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4421343917/10000000000) := imul_nn (4345012011/10000000000) (4421343917/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7632723131/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (767338033/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4345012011/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4421343917/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1142805/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1142805/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2241/2048) (4587/1048576) (by norm_num) hx3
  have hc3 : (4548319679/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (462610543/1000000000) := cos_encl2 _ (2241/2048) (isub (4548319679/10000000000) (462610543/1000000000) (imul_nn (286699413/625000000) (4587234501/10000000000) pt35.1 hd3.1 (by norm_num)) (imul_px (-38870929/10000000000) (38870929/10000000000) pt35.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1773127797/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8905857761/10000000000) := sin_encl2 _ (2241/2048) (iadd (1773127797/2000000000) (8905857761/10000000000) (imul_nn (4442852931/5000000000) (2221447721/2500000000) pt35.2 hd3.1 (by norm_num)) (imul_px (-20066877/10000000000) (20066877/10000000000) pt35.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2494165061/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1290372173/5000000000) := imul_nn (2494165061/10000000000) (1290372173/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (972331259/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2484135133/5000000000) := imul_nn (972331259/2000000000) (2484135133/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (17759611323/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8963752503/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4603334153/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9389614183/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1442237/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453635/1048576) := imul_nn (1442237/1048576) (1453635/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (707/512) (5699/1048576) (by norm_num) hx4
  have hc4 : (366913889/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1941342289/10000000000) := cos_encl2 _ (707/512) (isub (366913889/2000000000) (1941342289/10000000000) (imul_nn (471985481/2500000000) (188796981/1000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-53372479/10000000000) (53372479/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4904877633/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9830422501/10000000000) := sin_encl2 _ (707/512) (iadd (4904877633/5000000000) (9830422501/10000000000) (imul_nn (9820016363/10000000000) (2455040351/2500000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-10261097/10000000000) (10261097/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (429786181/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (929518157/10000000000) := imul_nn (429786181/5000000000) (929518157/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2298139907/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (235341193/500000000) := imul_nn (2298139907/5000000000) (235341193/500000000) hp4 hs4 (by norm_num)
  have hS4 : (3723836737/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18857023163/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (345073703/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14096438043/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (837087/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (837087/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3283/2048) (3361/524288) (by norm_num) hx5
  have hc5 : (-386327061/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-64543763/2500000000) := cos_encl2 _ (3283/2048) (isub (-386327061/10000000000) (-64543763/2500000000) (imul_py (-10070449/312500000) (-64449549/2000000000) pt37.1 hd5.1 (by norm_num)) (imul_px (-64072693/10000000000) (64072693/10000000000) pt37.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1951667/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4998436051/5000000000) := sin_encl2 _ (3283/2048) (iadd (1951667/1953125) (4998436051/5000000000) (imul_nn (2498650221/2500000000) (4997403129/5000000000) pt37.2 hd5.1 (by norm_num)) (imul_nx (-516461/2500000000) (516461/2500000000) pt37.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-164296173/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-669183/62500000) := imul_px (-164296173/10000000000) (-669183/62500000) hp5 hc5 (by norm_num)
  have hi5 : (1036015607/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (531430487/1250000000) := imul_nn (1036015607/2500000000) (531430487/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (2306860939/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18749953883/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4486752637/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18347881939/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (465981/262144) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (469699/262144) := imul_nn (465981/262144) (469699/262144) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3655/2048) (1859/262144) (by norm_num) hx6
  have hc6 : (-1095874331/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-25663703/125000000) := cos_encl2 _ (3655/2048) (isub (-1095874331/5000000000) (-25663703/125000000) (imul_py (-132653071/625000000) (-1061197883/5000000000) pt38.1 hd6.1 (by norm_num)) (imul_px (-34649763/5000000000) (34649763/5000000000) pt38.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756867929/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4893608221/5000000000) := sin_encl2 _ (3655/2048) (iadd (9756867929/10000000000) (4893608221/5000000000) (imul_nn (390876773/400000000) (4886082523/5000000000) pt38.2 hd6.1 (by norm_num)) (imul_nx (-3762849/2500000000) (3762849/2500000000) pt38.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-211513499/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-770650841/10000000000) := imul_px (-211513499/2500000000) (-770650841/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3662340971/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3778039753/10000000000) := imul_nn (3662340971/10000000000) (3778039753/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4402208379/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (8989651521/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21609351519/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5531480423/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-8427798301/10000000000) (-3989501343/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (1072026423/500000000) (5531480423/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-634540497/1250000000) (-2311952523/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7936406183/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (238075349/250000000) := iadd (7936406183/10000000000) (238075349/250000000) (iadd (13012730159/10000000000) (7073459503/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2183908063/1250000000) (8989651521/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-5185762897/5000000000) (-9791737407/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (10987022913/5000000000) (11334119259/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4594763393/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (637678301/1000000000) := isub (4594763393/10000000000) (637678301/1000000000) (isub (27263001911/10000000000) (7087707209/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7936406183/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4594763393/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (1) (404769/1048576) (7936406183/10000000000) (4594763393/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (63/64) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (63/64) ≤ t ∧ t ≤ (1) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp21 rp22 h1 h2
  have hx2 : (357487/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (363409/524288) := imul_nn (357487/524288) (363409/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (11/16) (2961/524288) (by norm_num) hx2
  have hc2 : (7692385763/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1941047477/2500000000) := cos_encl2 _ (11/16) (isub (7692385763/10000000000) (1941047477/2500000000) (imul_nn (7728226209/10000000000) (3864174731/5000000000) pt39.1 hd2.1 (by norm_num)) (imul_px (-17920223/5000000000) (17920223/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6302322507/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3194858943/5000000000) := sin_encl2 _ (11/16) (iadd (6302322507/10000000000) (3194858943/5000000000) (imul_nn (793246199/1250000000) (6346070801/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_px (-8729417/2000000000) (8729417/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5208726707/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2657299237/5000000000) := imul_nn (5208726707/10000000000) (2657299237/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4267476511/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4373770519/10000000000) := imul_nn (4267476511/10000000000) (4373770519/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15208726707/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7657299237/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4267476511/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4373770519/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3 : (1133589/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1151979/1048576) := imul_nn (1133589/1048576) (1151979/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (279/256) (9195/1048576) (by norm_num) hx3
  have hc3 : (2274159403/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4703981257/10000000000) := cos_encl2 _ (279/256) (isub (2274159403/5000000000) (4703981257/10000000000) (imul_nn (578257637/1250000000) (4626238967/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-7774229/1000000000) (7774229/1000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4412318943/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1113264257/1250000000) := sin_encl2 _ (279/256) (iadd (4412318943/5000000000) (1113264257/1250000000) (imul_nn (8865205539/10000000000) (8865546403/10000000000) pt40.2 hd3.1 (by norm_num)) (imul_px (-40567653/10000000000) (40567653/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2451715599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1289763353/5000000000) := imul_nn (2451715599/10000000000) (1289763353/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2378406537/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1220963573/2500000000) := imul_nn (2378406537/5000000000) (1220963573/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8830221153/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (894706259/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1804857917/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9257624811/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp25 rp26 h1 h2
  have hx4 : (1430921/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1453687/1048576) := imul_nn (1430921/1048576) (1453687/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2817/2048) (11383/1048576) (by norm_num) hx4
  have hc4 : (45852003/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (63974381/312500000) := cos_encl2 _ (2817/2048) (isub (45852003/250000000) (63974381/312500000) (imul_nn (97028649/500000000) (485171833/2500000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-5324643/500000000) (5324643/500000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9788233843/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2457736703/2500000000) := sin_encl2 _ (2817/2048) (iadd (9788233843/10000000000) (2457736703/2500000000) (imul_nn (4904650657/5000000000) (9809879341/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-21067471/10000000000) (21067471/10000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (420464587/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (959189983/10000000000) := imul_nn (420464587/5000000000) (959189983/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4487923573/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4606211869/10000000000) := imul_nn (4487923573/10000000000) (4606211869/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (462534287/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18853315163/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6756106579/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (346595917/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp27 rp28 h1 h2
  have hx5 : (830431/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (843809/524288) := imul_nn (830431/524288) (843809/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1635/1024) (6689/524288) (by norm_num) hx5
  have hc5 : (-96586131/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-131243827/10000000000) := cos_encl2 _ (1635/1024) (isub (-96586131/2500000000) (-131243827/10000000000) (imul_py (-64701177/2500000000) (-258783643/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-15942477/1250000000) (15942477/1250000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1998506991/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9999952343/10000000000) := sin_encl2 _ (1635/1024) (iadd (1998506991/2000000000) (9999952343/10000000000) (imul_nn (2498959213/2500000000) (4998325223/5000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-3301897/10000000000) (3301897/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-20027913/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-6634651/1250000000) := imul_px (-20027913/1250000000) (-6634651/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (808229801/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2073570741/5000000000) := imul_nn (808229801/2000000000) (2073570741/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1146321761/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3760047591/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17553362163/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9005489081/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6 : (1849439/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1878945/1048576) := imul_nn (1849439/1048576) (1878945/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3641/2048) (14753/1048576) (by norm_num) hx6
  have hc6 : (-274161139/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1917703743/10000000000) := cos_encl2 _ (3641/2048) (isub (-274161139/1250000000) (-1917703743/10000000000) (imul_py (-513899539/2500000000) (-2055394699/10000000000) pt43.1 hd6.1 (by norm_num)) (imul_px (-34422739/2500000000) (34422739/2500000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9756555553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (2453841723/2500000000) := sin_encl2 _ (3641/2048) (iadd (9756555553/10000000000) (2453841723/2500000000) (imul_nn (9785476909/10000000000) (305826423/312500000) pt43.2 hd6.1 (by norm_num)) (imul_nx (-7230339/2500000000) (7230339/2500000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-164654867/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-139991371/2000000000) := imul_px (-164654867/2000000000) (-139991371/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1780558641/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1842151043/5000000000) := imul_nn (1780558641/5000000000) (1842151043/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (17517873841/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (181002811/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4222895889/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2711910031/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4100844937/5000000000) (-1532813961/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (20784565703/10000000000) (2711910031/1250000000) hT hI6 (by norm_num)
  have e3 := icmul (-493964601/1000000000) (-419974113/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (7643229819/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (9831469313/10000000000) := iadd (7643229819/10000000000) (9831469313/10000000000) (iadd (12582875829/10000000000) (14031210443/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8622078531/5000000000) (181002811/100000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9830673863/10000000000) (-9237584757/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (5341675923/2500000000) (5526453129/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4375929303/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6564251271/10000000000) := isub (4375929303/10000000000) (6564251271/10000000000) (isub (26481741819/10000000000) (27930954963/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7643229819/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4375929303/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (35/64) (9/16) (1) (3148753/8388608) (7643229819/10000000000) (4375929303/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (31/32) ≤ t) (h4 : t ≤ (1)) : ZC σ t := by
  rcases le_total t (63/64) with g1 | g1
  · 
    rcases le_total σ (35/64) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (35/64) with g3 | g3
    · 
      rcases le_total t (127/128) with g4 | g4
      · 
        exact bx2 σ t h1 g3 g1 g4
      · 
        exact bx3 σ t h1 g3 g4 h4
    · 
      exact bx4 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (31/32) ≤ |s.im| → |s.im| ≤ (1) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c24
end EM

#print axioms EM.RB_T100_c24.zeta_ne_zero_rect
