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

namespace RB_T100_c8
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

theorem pt0 : ((4515530507/5000000000) ≤ Real.cos (909/2048) ∧ Real.cos (909/2048) ≤ (1806212203/2000000000)) ∧ ((4294174769/10000000000) ≤ Real.sin (909/2048) ∧ Real.sin (909/2048) ≤ (429417477/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3812547299/5000000000) ≤ Real.cos (1441/2048) ∧ Real.cos (1441/2048) ≤ (7625094599/10000000000)) ∧ ((6469770657/10000000000) ≤ Real.sin (1441/2048) ∧ Real.sin (1441/2048) ≤ (3234885329/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((3154112327/5000000000) ≤ Real.cos (1819/2048) ∧ Real.cos (1819/2048) ≤ (1261644931/2000000000)) ∧ ((7759271983/10000000000) ≤ Real.sin (1819/2048) ∧ Real.sin (1819/2048) ≤ (484954499/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((5137468193/10000000000) ≤ Real.cos (33/32) ∧ Real.cos (33/32) ≤ (2568734097/5000000000)) ∧ ((2144854607/2500000000) ≤ Real.sin (33/32) ∧ Real.sin (33/32) ≤ (8579418429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp12 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp13 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp15 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt16 : ((446726709/500000000) ≤ Real.cos (477/1024) ∧ Real.cos (477/1024) ≤ (8934534181/10000000000)) ∧ ((2245779317/5000000000) ≤ Real.sin (477/1024) ∧ Real.sin (477/1024) ≤ (898311727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt17 : ((7396263997/10000000000) ≤ Real.cos (189/256) ∧ Real.cos (189/256) ≤ (3698131999/5000000000)) ∧ ((3365088367/5000000000) ≤ Real.sin (189/256) ∧ Real.sin (189/256) ≤ (1346035347/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt18 : ((1193036041/2000000000) ≤ Real.cos (477/512) ∧ Real.cos (477/512) ≤ (2982590103/5000000000)) ∧ ((8025996829/10000000000) ≤ Real.sin (477/512) ∧ Real.sin (477/512) ≤ (802599683/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt19 : ((4699669703/10000000000) ≤ Real.cos (2215/2048) ∧ Real.cos (2215/2048) ≤ (587458713/1250000000)) ∧ ((551677501/625000000) ≤ Real.sin (2215/2048) ∧ Real.sin (2215/2048) ≤ (8826840017/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((358987677/1000000000) ≤ Real.cos (2465/2048) ∧ Real.cos (2465/2048) ≤ (3589876771/10000000000)) ∧ ((9333422993/10000000000) ≤ Real.sin (2465/2048) ∧ Real.sin (2465/2048) ≤ (4666711497/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp21 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp25 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (5/8) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5/8) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (226921/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (238487/524288) := imul_nn (226921/524288) (238487/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (909/2048) (5783/524288) (by norm_num) hx2
  have hc2 : (1796629207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (907842661/1000000000) := cos_encl2 _ (909/2048) (isub (1796629207/2000000000) (907842661/1000000000) (imul_nn (903051163/1000000000) (1806212203/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-9473119/2000000000) (9473119/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4194299159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2196894577/5000000000) := sin_encl2 _ (909/2048) (iadd (4194299159/10000000000) (2196894577/5000000000) (imul_nn (4293913543/10000000000) (429417477/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6225899/625000000) (6225899/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3107965471/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1604854633/2500000000) := imul_nn (3107965471/5000000000) (1604854633/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (14511327/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3106878839/10000000000) := imul_nn (14511327/50000000) (3106878839/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8107965471/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4104854633/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (14511327/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3106878839/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (359799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (359799/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1441/2048) (9097/524288) (by norm_num) hx3
  have hc3 : (3755844409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1934338141/2500000000) := cos_encl2 _ (1441/2048) (isub (3755844409/5000000000) (1934338141/2500000000) (imul_nn (7623946783/10000000000) (7625094599/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22451593/2000000000) (22451593/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6336492589/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6602074823/10000000000) := sin_encl2 _ (1441/2048) (iadd (6336492589/10000000000) (6602074823/10000000000) (imul_nn (3234398377/5000000000) (3234885329/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-26460833/2000000000) (26460833/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (838101871/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (446716389/1000000000) := imul_nn (838101871/2000000000) (446716389/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3534908343/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3811710789/10000000000) := imul_nn (3534908343/10000000000) (3811710789/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (20406440297/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10443291211/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6437173743/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1729647407/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (908521/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (954135/1048576) := imul_nn (908521/1048576) (954135/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1819/2048) (22807/1048576) (by norm_num) hx4
  have hc4 : (153449121/250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (3238496157/5000000000) := cos_encl2 _ (1819/2048) (isub (153449121/250000000) (3238496157/5000000000) (imul_nn (6306732499/10000000000) (1261644931/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-168767659/10000000000) (168767659/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (762022987/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (789647871/1000000000) := sin_encl2 _ (1819/2048) (iadd (762022987/1000000000) (789647871/1000000000) (imul_nn (1939359149/2500000000) (484954499/625000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-68603363/5000000000) (68603363/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (183679169/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (323849693/1000000000) := imul_nn (183679169/625000000) (323849693/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (3648577407/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3948240297/10000000000) := imul_nn (3648577407/10000000000) (3948240297/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (23345307001/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3015634919/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (201715023/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (434673197/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1054761/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1107927/1048576) := imul_nn (1054761/1048576) (1107927/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (33/32) (26583/1048576) (by norm_num) hx5
  have hc5 : (1229578983/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (535496953/1000000000) := cos_encl2 _ (33/32) (isub (1229578983/2500000000) (535496953/1000000000) (imul_nn (1283954317/2500000000) (2568734097/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-27187667/1250000000) (27187667/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (8446418781/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (217741527/250000000) := sin_encl2 _ (33/32) (iadd (8446418781/10000000000) (217741527/250000000) (imul_nn (1072082679/1250000000) (8579418429/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-130242651/10000000000) (130242651/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (522911801/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2394816107/10000000000) := imul_nn (522911801/2500000000) (2394816107/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1796034301/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1947540179/5000000000) := imul_nn (1796034301/5000000000) (1947540179/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (5087390841/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (26519895459/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1709727469/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (14761910283/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-1325994773/1000000000) (-11923572283/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1709727469/2000000000) (1210937953/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (522911801/500000000) (2394816107/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1149385127/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2434502969/2500000000) := iadd (1149385127/2000000000) (2434502969/2500000000) (iadd (-942262077/2000000000) (-2236068659/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7949048189/5000000000) (3480736279/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3690477571/5000000000) (-801434751/1250000000) hM hI5 (by norm_num)
  have f3 := icmul (1796034301/1000000000) (1947540179/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (708543149/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6824293527/10000000000) := isub (708543149/2500000000) (6824293527/10000000000) (isub (11154787193/5000000000) (24784636537/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1149385127/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (708543149/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (1/2) (17/32) (21/32) (3751501/8388608) (1149385127/2000000000) (708543149/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (5/8) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5/8) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp12 rp13 h1 h2
  have hx2 : (226921/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (238487/524288) := imul_nn (226921/524288) (238487/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (909/2048) (5783/524288) (by norm_num) hx2
  have hc2 : (1796629207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (907842661/1000000000) := cos_encl2 _ (909/2048) (isub (1796629207/2000000000) (907842661/1000000000) (imul_nn (903051163/1000000000) (1806212203/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-9473119/2000000000) (9473119/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4194299159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2196894577/5000000000) := sin_encl2 _ (909/2048) (iadd (4194299159/10000000000) (2196894577/5000000000) (imul_nn (4293913543/10000000000) (429417477/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6225899/625000000) (6225899/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (380171007/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6281863499/10000000000) := imul_nn (380171007/625000000) (6281863499/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1420037861/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (23752381/78125000) := imul_nn (1420037861/5000000000) (23752381/78125000) hp2 hs2 (by norm_num)
  have hS2 : (1005171007/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16281863499/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1420037861/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (23752381/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp14 rp15 h1 h2
  have hx3 : (359799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (359799/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1441/2048) (9097/524288) (by norm_num) hx3
  have hc3 : (3755844409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1934338141/2500000000) := cos_encl2 _ (1441/2048) (isub (3755844409/5000000000) (1934338141/2500000000) (imul_nn (7623946783/10000000000) (7625094599/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22451593/2000000000) (22451593/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6336492589/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6602074823/10000000000) := sin_encl2 _ (1441/2048) (iadd (6336492589/10000000000) (6602074823/10000000000) (imul_nn (3234398377/5000000000) (3234885329/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-26460833/2000000000) (26460833/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (506135493/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2697751/6250000) := imul_nn (506135493/1250000000) (2697751/6250000) hp3 hc3 (by norm_num)
  have hi3 : (3415608797/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1841534691/5000000000) := imul_nn (3415608797/10000000000) (1841534691/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2516477507/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20598265099/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6255684519/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (134467483/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-4827718383/5000000000) (-4403835637/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (488725353/1250000000) (2206107143/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (1518406479/1250000000) (8093253/6250000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (640161789/1000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2138436953/2500000000) := iadd (640161789/1000000000) (2138436953/2500000000) (iadd (-2872816971/5000000000) (-1098864247/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2516477507/2000000000) (844850717/625000000) hT hS3 (by norm_num)
  have f2 := imul_py (-3151581633/10000000000) (-2736861977/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (10246826391/10000000000) (5524604073/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2135020683/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3211183357/5000000000) := isub (2135020683/5000000000) (3211183357/5000000000) (isub (1914906189/1250000000) (3333838621/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (640161789/1000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2135020683/5000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (21/32) (9359429/16777216) (640161789/1000000000) (2135020683/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (21/32) ≤ t) (h4 : t ≤ (11/16)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (11/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (499923/1048576) := imul_nn (476973/1048576) (499923/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (477/1024) (11475/1048576) (by norm_num) hx2
  have hc2 : (4442423103/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4491843581/5000000000) := cos_encl2 _ (477/1024) (isub (4442423103/5000000000) (4491843581/5000000000) (imul_nn (8933999187/10000000000) (8934534181/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-49152981/10000000000) (49152981/10000000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393515387/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4589332931/10000000000) := sin_encl2 _ (477/1024) (iadd (4393515387/10000000000) (4589332931/10000000000) (imul_nn (4491289683/10000000000) (898311727/2000000000) pt16.2 hd2.1 (by norm_num)) (imul_px (-12221787/1250000000) (12221787/1250000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (192122247/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6352427611/10000000000) := imul_nn (192122247/312500000) (6352427611/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3040114023/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1622574601/5000000000) := imul_nn (3040114023/10000000000) (1622574601/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (504622247/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16352427611/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3040114023/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1622574601/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (792303/1048576) := imul_nn (755985/1048576) (792303/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (189/256) (18159/1048576) (by norm_num) hx3
  have hc3 : (7278603241/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (469550979/625000000) := cos_encl2 _ (189/256) (isub (7278603241/10000000000) (469550979/625000000) (imul_nn (7395154907/10000000000) (3698131999/5000000000) pt17.1 hd3.1 (by norm_num)) (imul_px (-58275833/5000000000) (58275833/5000000000) pt17.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601080713/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1714565887/2500000000) := sin_encl2 _ (189/256) (iadd (6601080713/10000000000) (1714565887/2500000000) (imul_nn (3364583763/5000000000) (1346035347/2000000000) pt17.2 hd3.1 (by norm_num)) (imul_px (-128086813/10000000000) (128086813/10000000000) pt17.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1015119759/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1084381853/2500000000) := imul_nn (1015119759/2500000000) (1084381853/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1841256417/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3959621461/10000000000) := imul_nn (1841256417/5000000000) (3959621461/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1010419547/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20689955023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6722626857/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (7204770663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (953947/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (999845/1048576) := imul_nn (953947/1048576) (999845/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (477/512) (22949/1048576) (by norm_num) hx4
  have hc4 : (5788095631/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1228167229/2000000000) := cos_encl2 _ (477/512) (isub (5788095631/10000000000) (1228167229/2000000000) (imul_nn (596375157/1000000000) (2982590103/5000000000) pt18.1 hd4.1 (by norm_num)) (imul_px (-175655939/10000000000) (175655939/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (7893521467/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (163131/200000) := sin_encl2 _ (477/512) (iadd (7893521467/10000000000) (163131/200000) (imul_nn (8024074637/10000000000) (802599683/1000000000) pt18.2 hd4.1 (by norm_num)) (imul_px (-13055317/1000000000) (13055317/1000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (554269761/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (614083761/2000000000) := imul_nn (554269761/2000000000) (614083761/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (377942983/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4078275973/10000000000) := imul_nn (377942983/1000000000) (4078275973/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4595947949/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5940093457/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10502056687/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2820761659/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1107499/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1160661/1048576) := imul_nn (1107499/1048576) (1160661/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (2215/2048) (26581/1048576) (by norm_num) hx5
  have hc5 : (4474402677/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2461713359/5000000000) := cos_encl2 _ (2215/2048) (isub (4474402677/10000000000) (2461713359/5000000000) (imul_nn (4698159691/10000000000) (587458713/1250000000) pt19.1 hd5.1 (by norm_num)) (imul_px (-111878507/5000000000) (111878507/5000000000) pt19.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (870486911/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1789194969/2000000000) := sin_encl2 _ (2215/2048) (iadd (870486911/1000000000) (1789194969/2000000000) (imul_nn (4412001969/5000000000) (8826840017/10000000000) pt19.2 hd5.1 (by norm_num)) (imul_px (-29783707/2500000000) (29783707/2500000000) pt19.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (7433051/39062500) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2201824219/10000000000) := imul_nn (7433051/39062500) (2201824219/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (925495403/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (500095391/1250000000) := imul_nn (925495403/2500000000) (500095391/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (24882600801/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25962198047/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14204038299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3820952441/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp21 rp22 h1 h2
  have hx6 : (1232487/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1291673/1048576) := imul_nn (1232487/1048576) (1291673/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (2465/2048) (29593/1048576) (by norm_num) hx6
  have hc6 : (3325038477/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192664271/500000000) := cos_encl2 _ (2465/2048) (isub (3325038477/10000000000) (192664271/500000000) (imul_nn (1794223563/5000000000) (3589876771/10000000000) pt20.1 hd6.1 (by norm_num)) (imul_px (-263408649/10000000000) (263408649/10000000000) pt20.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (4614196109/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4717368399/5000000000) := sin_encl2 _ (2465/2048) (iadd (4614196109/5000000000) (4717368399/5000000000) (imul_nn (4664853011/5000000000) (4666711497/5000000000) pt20.2 hd6.1 (by norm_num)) (imul_px (-25328451/2500000000) (25328451/2500000000) pt20.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (320880761/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (786548851/5000000000) := imul_nn (320880761/2500000000) (786548851/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (712464181/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1925858217/5000000000) := imul_nn (712464181/2000000000) (1925858217/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5233224769/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (27535295749/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4441589801/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9567763099/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-110141183/80000000) (-1533171319/1250000000) hM hS6 (by norm_num)
  have e2 := imul_nn (11659173227/10000000000) (6577837131/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (962642283/1250000000) (2359646553/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (87385369/156250000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (5164444961/5000000000) := iadd (87385369/156250000) (5164444961/5000000000) (iadd (-263559331/1250000000) (89030371/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17171518773/10000000000) (4732628957/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9567763099/10000000000) (-2081995219/2500000000) hM hI6 (by norm_num)
  have f3 := icmul (2137392543/1000000000) (5777574651/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (477840209/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (7124353497/10000000000) := isub (477840209/2000000000) (7124353497/10000000000) (isub (25499499649/10000000000) (28498278927/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (87385369/156250000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (477840209/2000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (1/2) (17/32) (11/16) (856159/2097152) (87385369/156250000) (477840209/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (21/32) ≤ t) (h4 : t ≤ (11/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (11/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp12 rp13 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (499923/1048576) := imul_nn (476973/1048576) (499923/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (477/1024) (11475/1048576) (by norm_num) hx2
  have hc2 : (4442423103/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4491843581/5000000000) := cos_encl2 _ (477/1024) (isub (4442423103/5000000000) (4491843581/5000000000) (imul_nn (8933999187/10000000000) (8934534181/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-49152981/10000000000) (49152981/10000000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393515387/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4589332931/10000000000) := sin_encl2 _ (477/1024) (iadd (4393515387/10000000000) (4589332931/10000000000) (imul_nn (4491289683/10000000000) (898311727/2000000000) pt16.2 hd2.1 (by norm_num)) (imul_px (-12221787/1250000000) (12221787/1250000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1203234917/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1243261611/2000000000) := imul_nn (1203234917/2000000000) (1243261611/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (92967829/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (79390307/250000000) := imul_nn (92967829/312500000) (79390307/250000000) hp2 hs2 (by norm_num)
  have hS2 : (3203234917/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3243261611/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (92967829/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (79390307/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp14 rp15 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (792303/1048576) := imul_nn (755985/1048576) (792303/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (189/256) (18159/1048576) (by norm_num) hx3
  have hc3 : (7278603241/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (469550979/625000000) := cos_encl2 _ (189/256) (isub (7278603241/10000000000) (469550979/625000000) (imul_nn (7395154907/10000000000) (3698131999/5000000000) pt17.1 hd3.1 (by norm_num)) (imul_px (-58275833/5000000000) (58275833/5000000000) pt17.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601080713/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1714565887/2500000000) := sin_encl2 _ (189/256) (iadd (6601080713/10000000000) (1714565887/2500000000) (imul_nn (3364583763/5000000000) (1346035347/2000000000) pt17.2 hd3.1 (by norm_num)) (imul_px (-128086813/10000000000) (128086813/10000000000) pt17.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (122607563/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4191140223/10000000000) := imul_nn (122607563/312500000) (4191140223/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3558231787/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1912994109/5000000000) := imul_nn (3558231787/10000000000) (1912994109/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (19939616601/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10203724139/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1306640463/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3500800249/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-9565991381/10000000000) (-4361791131/5000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (4287414019/10000000000) (4813600343/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (367822689/312500000) (12573420669/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (3245874343/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (6930751/8000000) := iadd (3245874343/5000000000) (6930751/8000000) (iadd (-2639288681/5000000000) (-3909981919/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6542686697/5000000000) (3507530173/2500000000) hT hS3 (by norm_num)
  have f2 := imul_py (-1641000117/5000000000) (-714569003/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (10674695361/10000000000) (5738982327/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (279105297/625000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1327485113/2000000000) := isub (279105297/625000000) (1327485113/2000000000) (isub (7971824703/5000000000) (8656060463/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3245874343/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (279105297/625000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (11/16) (9359429/16777216) (3245874343/5000000000) (279105297/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (5/8) ≤ t) (h4 : t ≤ (21/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (5/8) ≤ t ∧ t ≤ (21/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (226921/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (238487/524288) := imul_nn (226921/524288) (238487/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (909/2048) (5783/524288) (by norm_num) hx2
  have hc2 : (1796629207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (907842661/1000000000) := cos_encl2 _ (909/2048) (isub (1796629207/2000000000) (907842661/1000000000) (imul_nn (903051163/1000000000) (1806212203/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-9473119/2000000000) (9473119/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4194299159/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2196894577/5000000000) := sin_encl2 _ (909/2048) (iadd (4194299159/10000000000) (2196894577/5000000000) (imul_nn (4293913543/10000000000) (429417477/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-6225899/625000000) (6225899/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (9319757/16000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3073627963/5000000000) := imul_nn (9319757/16000000) (3073627963/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2719665861/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2975157213/10000000000) := imul_nn (2719665861/10000000000) (2975157213/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (25319757/16000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8073627963/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2719665861/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2975157213/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (359799/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (377993/524288) := imul_nn (359799/524288) (377993/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1441/2048) (9097/524288) (by norm_num) hx3
  have hc3 : (3755844409/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1934338141/2500000000) := cos_encl2 _ (1441/2048) (isub (3755844409/5000000000) (1934338141/2500000000) (imul_nn (7623946783/10000000000) (7625094599/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22451593/2000000000) (22451593/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6336492589/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6602074823/10000000000) := sin_encl2 _ (1441/2048) (iadd (6336492589/10000000000) (6602074823/10000000000) (imul_nn (3234398377/5000000000) (3234885329/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-26460833/2000000000) (26460833/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (756078079/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1042681883/2500000000) := imul_nn (756078079/2000000000) (1042681883/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (637790417/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3558769619/10000000000) := imul_nn (637790417/2000000000) (3558769619/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (490130963/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10158991729/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2954308973/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (408370427/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8889117763/10000000000) (-1470392889/2000000000) hM hS3 (by norm_num)
  have e2 := imul_nn (461610777/1250000000) (1071972371/2500000000) hT hI3 (by norm_num)
  have e3 := icmul (2268234237/2000000000) (3128045649/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (3072469819/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1889621527/2000000000) := iadd (3072469819/5000000000) (1889621527/2000000000) (iadd (-5196231547/10000000000) (-3064074961/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (490130963/400000000) (2666735329/2000000000) hT hS3 (by norm_num)
  have f2 := imul_py (-2858592989/10000000000) (-2215731729/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1913371251/2000000000) (10676308857/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3792696947/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (6625413379/10000000000) := isub (3792696947/10000000000) (6625413379/10000000000) (isub (3617251451/2500000000) (8096134817/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3072469819/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3792696947/10000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (21/32) (4521779/8388608) (3072469819/5000000000) (3792696947/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (21/32) ≤ t) (h4 : t ≤ (11/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/32) ≤ t ∧ t ≤ (11/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp23 rp24 h1 h2
  have hx2 : (476973/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (499923/1048576) := imul_nn (476973/1048576) (499923/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (477/1024) (11475/1048576) (by norm_num) hx2
  have hc2 : (4442423103/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4491843581/5000000000) := cos_encl2 _ (477/1024) (isub (4442423103/5000000000) (4491843581/5000000000) (imul_nn (8933999187/10000000000) (8934534181/10000000000) pt16.1 hd2.1 (by norm_num)) (imul_px (-49152981/10000000000) (49152981/10000000000) pt16.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4393515387/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (4589332931/10000000000) := sin_encl2 _ (477/1024) (iadd (4393515387/10000000000) (4589332931/10000000000) (imul_nn (4491289683/10000000000) (898311727/2000000000) pt16.2 hd2.1 (by norm_num)) (imul_px (-12221787/1250000000) (12221787/1250000000) pt16.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1440277147/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3041552601/5000000000) := imul_nn (1440277147/2500000000) (3041552601/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2848841571/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (38844567/125000000) := imul_nn (2848841571/10000000000) (38844567/125000000) hp2 hs2 (by norm_num)
  have hS2 : (3940277147/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8041552601/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2848841571/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (38844567/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3 : (755985/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (792303/1048576) := imul_nn (755985/1048576) (792303/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (189/256) (18159/1048576) (by norm_num) hx3
  have hc3 : (7278603241/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (469550979/625000000) := cos_encl2 _ (189/256) (isub (7278603241/10000000000) (469550979/625000000) (imul_nn (7395154907/10000000000) (3698131999/5000000000) pt17.1 hd3.1 (by norm_num)) (imul_px (-58275833/5000000000) (58275833/5000000000) pt17.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (6601080713/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1714565887/2500000000) := sin_encl2 _ (189/256) (iadd (6601080713/10000000000) (1714565887/2500000000) (imul_nn (3364583763/5000000000) (1346035347/2000000000) pt17.2 hd3.1 (by norm_num)) (imul_px (-128086813/10000000000) (128086813/10000000000) pt17.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (3663085951/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4049693597/10000000000) := imul_nn (3663085951/10000000000) (4049693597/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3322110743/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3696865093/10000000000) := imul_nn (3322110743/10000000000) (3696865093/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (19424194539/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (20132798799/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3085476157/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (6804430453/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-352323979/400000000) (-910509119/1250000000) hM hS3 (by norm_num)
  have e2 := imul_nn (126552733/312500000) (4678045937/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (10989257853/10000000000) (12149080791/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (3115422917/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (596440861/625000000) := iadd (3115422917/5000000000) (596440861/625000000) (iadd (-4758412019/10000000000) (-521205403/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6373563833/5000000000) (553651967/400000000) hT hS3 (by norm_num)
  have f2 := imul_py (-744234581/2500000000) (-2314107117/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (9966332229/10000000000) (11090595279/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (248164969/625000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (685190527/1000000000) := isub (248164969/625000000) (685190527/1000000000) (isub (15061234783/10000000000) (16818237499/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3115422917/5000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (248164969/625000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (11/16) (4521779/8388608) (3115422917/5000000000) (248164969/625000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (5/8) ≤ t) (h4 : t ≤ (11/16)) : ZC σ t := by
  rcases le_total σ (9/16) with g1 | g1
  · 
    rcases le_total t (21/32) with g2 | g2
    · 
      rcases le_total σ (17/32) with g3 | g3
      · 
        exact bx0 σ t h1 g3 h3 g2
      · 
        exact bx1 σ t g3 g1 h3 g2
    · 
      rcases le_total σ (17/32) with g4 | g4
      · 
        exact bx2 σ t h1 g4 g2 h4
      · 
        exact bx3 σ t g4 g1 g2 h4
  · 
    rcases le_total t (21/32) with g5 | g5
    · 
      exact bx4 σ t g1 h2 h3 g5
    · 
      exact bx5 σ t g1 h2 g5 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (5/8) → (5/8) ≤ |s.im| → |s.im| ≤ (11/16) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T100_c8
end EM

#print axioms EM.RB_T100_c8.zeta_ne_zero_rect
