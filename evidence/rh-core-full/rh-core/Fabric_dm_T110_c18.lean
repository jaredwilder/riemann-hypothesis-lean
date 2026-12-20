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

namespace RB_T110_c18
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

theorem logb9 : (549306144333821/250000000000000) ≤ Real.log (((9:ℕ)):ℝ) ∧ Real.log (((9:ℕ)):ℝ) ≤ (2197224577337111/1000000000000000) :=
  log_next 8 (by norm_num) 40 (2079441541678901/1000000000000000) (2079441541680727/1000000000000000) (549306144333821/250000000000000) (2197224577337111/1000000000000000) logb8.1 logb8.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((7982064829/10000000000) ≤ Real.cos (331/512) ∧ Real.cos (331/512) ≤ (798206483/1000000000)) ∧ ((3011919697/5000000000) ≤ Real.sin (331/512) ∧ Real.sin (331/512) ≤ (1204767879/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((5195996067/10000000000) ≤ Real.cos (1049/1024) ∧ Real.cos (1049/1024) ≤ (1298999017/2500000000)) ∧ ((534006177/625000000) ≤ Real.sin (1049/1024) ∧ Real.sin (1049/1024) ≤ (8544098833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((686841759/2500000000) ≤ Real.cos (2647/2048) ∧ Real.cos (2647/2048) ≤ (2747367037/10000000000)) ∧ ((2403798743/2500000000) ≤ Real.sin (2647/2048) ∧ Real.sin (2647/2048) ≤ (9615194973/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((702501351/10000000000) ≤ Real.cos (3073/2048) ∧ Real.cos (3073/2048) ≤ (87812669/1250000000)) ∧ ((9975294073/10000000000) ≤ Real.sin (3073/2048) ∧ Real.sin (3073/2048) ≤ (4987647037/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-124918771/1250000000) ≤ Real.cos (1711/1024) ∧ Real.cos (1711/1024) ≤ (-999350167/10000000000)) ∧ ((497496983/500000000) ≤ Real.sin (1711/1024) ∧ Real.sin (1711/1024) ≤ (9949939661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1206265081/5000000000) ≤ Real.cos (929/512) ∧ Real.cos (929/512) ≤ (-2412530161/10000000000)) ∧ ((4852311259/5000000000) ≤ Real.sin (929/512) ∧ Real.sin (929/512) ≤ (9704622519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-224942053/625000000) ≤ Real.cos (3971/2048) ∧ Real.cos (3971/2048) ≤ (-3599072847/10000000000)) ∧ ((9329880741/10000000000) ≤ Real.sin (3971/2048) ∧ Real.sin (3971/2048) ≤ (4664940371/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((7946632077/10000000000) ≤ Real.cos (167/256) ∧ Real.cos (167/256) ≤ (3973316039/5000000000)) ∧ ((189703301/312500000) ≤ Real.sin (167/256) ∧ Real.sin (167/256) ≤ (6070505633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((5116507057/10000000000) ≤ Real.cos (2117/2048) ∧ Real.cos (2117/2048) ≤ (2558253529/5000000000)) ∧ ((8591935493/10000000000) ≤ Real.sin (2117/2048) ∧ Real.sin (2117/2048) ≤ (4295967747/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((2629792273/10000000000) ≤ Real.cos (167/128) ∧ Real.cos (167/128) ≤ (1314896137/5000000000)) ∧ ((2412003739/2500000000) ≤ Real.sin (167/128) ∧ Real.sin (167/128) ≤ (9648014957/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((561183921/10000000000) ≤ Real.cos (1551/1024) ∧ Real.cos (1551/1024) ≤ (280591961/5000000000)) ∧ ((9984241213/10000000000) ≤ Real.sin (1551/1024) ∧ Real.sin (1551/1024) ≤ (4992120607/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-1149839371/10000000000) ≤ Real.cos (3453/2048) ∧ Real.cos (3453/2048) ≤ (-114983937/1000000000)) ∧ ((993367351/1000000000) ≤ Real.sin (3453/2048) ∧ Real.sin (3453/2048) ≤ (9933673511/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((-1286651103/5000000000) ≤ Real.cos (1875/1024) ∧ Real.cos (1875/1024) ≤ (-514660441/2000000000)) ∧ ((9663235263/10000000000) ≤ Real.sin (1875/1024) ∧ Real.sin (1875/1024) ≤ (150988051/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-1881255093/5000000000) ≤ Real.cos (4007/2048) ∧ Real.cos (4007/2048) ≤ (-752502037/2000000000)) ∧ ((9265177661/10000000000) ≤ Real.sin (4007/2048) ∧ Real.sin (4007/2048) ≤ (4632588831/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-4764271107/10000000000) ≤ Real.cos (2117/1024) ∧ Real.cos (2117/1024) ≤ (-2382135553/5000000000)) ∧ ((4396069859/5000000000) ≤ Real.sin (2117/1024) ∧ Real.sin (2117/1024) ≤ (8792139719/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((7910926499/10000000000) ≤ Real.cos (337/512) ∧ Real.cos (337/512) ≤ (15821853/20000000)) ∧ ((47788777/78125000) ≤ Real.sin (337/512) ∧ Real.sin (337/512) ≤ (6116963457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((2516179399/5000000000) ≤ Real.cos (2137/2048) ∧ Real.cos (2137/2048) ≤ (5032358799/10000000000)) ∧ ((540093181/625000000) ≤ Real.sin (2137/2048) ∧ Real.sin (2137/2048) ≤ (8641490897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((1258275807/5000000000) ≤ Real.cos (337/256) ∧ Real.cos (337/256) ≤ (503310323/2000000000)) ∧ ((483908483/500000000) ≤ Real.sin (337/256) ∧ Real.sin (337/256) ≤ (9678169661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((106158107/2500000000) ≤ Real.cos (1565/1024) ∧ Real.cos (1565/1024) ≤ (424632429/10000000000)) ∧ ((9990980297/10000000000) ≤ Real.sin (1565/1024) ∧ Real.sin (1565/1024) ≤ (4995490149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-652453173/5000000000) ≤ Real.cos (3485/2048) ∧ Real.cos (3485/2048) ≤ (-260981269/2000000000)) ∧ ((9914495419/10000000000) ≤ Real.sin (3485/2048) ∧ Real.sin (3485/2048) ≤ (495724771/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-341670629/1250000000) ≤ Real.cos (473/256) ∧ Real.cos (473/256) ≤ (-2733365031/10000000000)) ∧ ((75149881/78125000) ≤ Real.sin (473/256) ∧ Real.sin (473/256) ≤ (9619184769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((7874949321/10000000000) ≤ Real.cos (85/128) ∧ Real.cos (85/128) ≤ (3937474661/5000000000)) ∧ ((6163211271/10000000000) ≤ Real.sin (85/128) ∧ Real.sin (85/128) ≤ (770401409/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((4951973303/10000000000) ≤ Real.cos (539/512) ∧ Real.cos (539/512) ≤ (618996663/1250000000)) ∧ ((8687805269/10000000000) ≤ Real.sin (539/512) ∧ Real.sin (539/512) ≤ (868780527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((2402965363/10000000000) ≤ Real.cos (85/64) ∧ Real.cos (85/64) ≤ (600741341/2500000000)) ∧ ((2426748821/2500000000) ≤ Real.sin (85/64) ∧ Real.sin (85/64) ≤ (1941399057/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((72000391/2500000000) ≤ Real.cos (1579/1024) ∧ Real.cos (1579/1024) ≤ (57600313/2000000000)) ∧ ((4997925947/5000000000) ≤ Real.sin (1579/1024) ∧ Real.sin (1579/1024) ≤ (1999170379/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((-181853007/1250000000) ≤ Real.cos (879/512) ∧ Real.cos (879/512) ≤ (-290964811/2000000000)) ∧ ((9893608389/10000000000) ≤ Real.sin (879/512) ∧ Real.sin (879/512) ≤ (989360839/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-362168531/1250000000) ≤ Real.cos (3819/2048) ∧ Real.cos (3819/2048) ≤ (-2897348247/10000000000)) ∧ ((9571069591/10000000000) ≤ Real.sin (3819/2048) ∧ Real.sin (3819/2048) ≤ (1196383699/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (297/320) ≤ t) (h4 : t ≤ (1199/1280)) : ZC σ t := by
  refine ⟨8, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (1199/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (674577/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (681199/1048576) := imul_nn (674577/1048576) (681199/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (331/512) (3311/1048576) (by norm_num) hx2
  have hc2 : (3981502033/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (40005429/50000000) := cos_encl2 _ (331/512) (isub (3981502033/5000000000) (40005429/50000000) (imul_nn (1995506259/2500000000) (798206483/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1902097/1000000000) (1902097/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (599860507/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (756130461/1250000000) := sin_encl2 _ (331/512) (iadd (599860507/1000000000) (756130461/1250000000) (imul_nn (6023809363/10000000000) (1204767879/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-25204293/10000000000) (25204293/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2785019713/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (17680073/31250000) := imul_nn (2785019713/5000000000) (17680073/31250000) hp2 hc2 (by norm_num)
  have hi2 : (4195962537/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (213866041/500000000) := imul_nn (4195962537/10000000000) (213866041/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7785019713/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (48930073/31250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4195962537/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (213866041/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269793/262144) := imul_nn (267295/262144) (269793/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1049/1024) (1249/262144) (by norm_num) hx3
  have hc3 : (1288807061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5236704913/10000000000) := cos_encl2 _ (1049/1024) (isub (1288807061/2500000000) (5236704913/10000000000) (imul_nn (5195937089/10000000000) (1298999017/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8141769/2000000000) (8141769/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519245233/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2142213863/2500000000) := sin_encl2 _ (1049/1024) (iadd (8519245233/10000000000) (2142213863/2500000000) (imul_nn (2136000463/2500000000) (8544098833/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-24756619/10000000000) (24756619/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (585143167/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1511706937/5000000000) := imul_nn (585143167/2000000000) (1511706937/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4834876267/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2473616223/5000000000) := imul_nn (4834876267/10000000000) (2473616223/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (18495755261/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9340518617/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2257709701/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4612276633/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (84305/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (85103/65536) := imul_nn (84305/65536) (85103/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2647/2048) (399/65536) (by norm_num) hx4
  have hc4 : (134438817/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1402953407/5000000000) := cos_encl2 _ (2647/2048) (isub (134438817/500000000) (1402953407/5000000000) (imul_nn (2747316117/10000000000) (2747367037/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-58539777/10000000000) (58539777/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2399572523/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192638433/200000000) := sin_encl2 _ (2647/2048) (iadd (2399572523/2500000000) (192638433/200000000) (imul_nn (9615016769/10000000000) (9615194973/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16726677/10000000000) (16726677/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (657790157/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (701476871/5000000000) := imul_nn (657790157/5000000000) (701476871/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2348153937/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2407980987/5000000000) := imul_nn (2348153937/5000000000) (2407980987/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (792453423/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (313812359/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6863573339/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (351012881/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (195741/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (197603/131072) := imul_nn (195741/131072) (197603/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3073/2048) (931/131072) (by norm_num) hx5
  have hc5 : (631629451/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (77335553/1000000000) := cos_encl2 _ (3073/2048) (isub (631629451/10000000000) (77335553/1000000000) (imul_nn (702483629/10000000000) (87812669/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-35427089/5000000000) (35427089/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9970052591/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4990141959/5000000000) := sin_encl2 _ (3073/2048) (iadd (9970052591/10000000000) (4990141959/5000000000) (imul_nn (1995008487/2000000000) (4987647037/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1247461/2500000000) (1247461/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (11018331/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (172927621/5000000000) := imul_nn (11018331/400000000) (172927621/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (1087003421/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4463320387/10000000000) := imul_nn (1087003421/2500000000) (4463320387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (401735877/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (10214923109/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9037580181/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18503835627/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1743757/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1760371/1048576) := imul_nn (1743757/1048576) (1760371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1711/1024) (8307/1048576) (by norm_num) hx6
  have hc6 : (-1078175307/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920493667/10000000000) := cos_encl2 _ (1711/1024) (isub (-1078175307/10000000000) (-920493667/10000000000) (imul_py (-124918771/1250000000) (-499659403/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-78825139/10000000000) (78825139/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9941710401/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4978928343/5000000000) := sin_encl2 _ (1711/1024) (iadd (9941710401/10000000000) (4978928343/5000000000) (imul_nn (4974813713/5000000000) (9949939661/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-316681/400000000) (316681/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-440163371/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-570961/15625000) := imul_px (-440163371/10000000000) (-570961/15625000) hp6 hc6 (by norm_num)
  have hi6 : (3946632813/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (508159913/1250000000) := imul_nn (3946632813/10000000000) (508159913/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (19646630479/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10032215589/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (880871727/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22569114931/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (946889/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (955703/524288) := imul_nn (946889/524288) (955703/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (929/512) (4407/524288) (by norm_num) hx7
  have hc7 : (-2494104167/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1165435463/5000000000) := cos_encl2 _ (929/512) (isub (-2494104167/10000000000) (-1165435463/5000000000) (imul_py (-1206265081/5000000000) (-2412444931/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-16314801/2000000000) (16314801/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1936800141/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9724901489/10000000000) := sin_encl2 _ (929/512) (iadd (1936800141/2000000000) (9724901489/10000000000) (imul_nn (388171187/400000000) (9704622519/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2027897/1000000000) (2027897/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-235670781/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-427301477/5000000000) := imul_px (-235670781/2500000000) (-427301477/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3550593693/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (229729291/625000000) := imul_nn (3550593693/10000000000) (229729291/625000000) hp7 hs7 (by norm_num)
  have hS7 : (3740789471/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (150076783/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6393096717/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26244783587/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (505933/262144) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (510643/262144) := imul_nn (505933/262144) (510643/262144) hT hL8 (by norm_num)
  have hd8 := dtrig _ (3971/2048) (2355/262144) (by norm_num) hx8
  have hc8 : (-1841444439/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-109847237/312500000) := cos_encl2 _ (3971/2048) (isub (-1841444439/5000000000) (-109847237/312500000) (imul_py (-224942053/625000000) (-1799463807/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-8381603/1000000000) (8381603/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (464858579/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9362213417/10000000000) := sin_encl2 _ (3971/2048) (iadd (464858579/500000000) (9362213417/10000000000) (imul_nn (1865900851/2000000000) (4664940371/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-1293307/400000000) (1293307/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1302098377/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-601524289/5000000000) := imul_px (-1302098377/10000000000) (-601524289/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (795490327/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (827510909/2500000000) := imul_nn (795490327/2500000000) (827510909/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (8700924489/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9003389823/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1797146761/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (29554827223/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-9003389823/10000000000) (-4214510299/5000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (133438147/50000000) (27684560813/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-1302098377/1250000000) (-601524289/625000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (7267452561/10000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (9631151591/10000000000) := iadd (7267452561/10000000000) (9631151591/10000000000) (iadd (17684239577/10000000000) (3851108043/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8075545541/5000000000) (8433644061/5000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-3694353403/2500000000) (-13927887397/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (795490327/312500000) (827510909/312500000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (3598629391/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (618901127/1000000000) := isub (3598629391/10000000000) (618901127/1000000000) (isub (30078978479/10000000000) (15822350867/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7267452561/10000000000)^2 ≤ PRe 8 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3598629391/10000000000)^2 ≤ PIm 8 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 8 σ t (1/2) (33/64) (1199/1280) (1482911/4194304) (7267452561/10000000000) (3598629391/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1199/1280) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨9, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1199/1280) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (680823/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (687241/1048576) := imul_nn (680823/1048576) (687241/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (167/256) (3209/1048576) (by norm_num) hx2
  have hc2 : (7928017047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1593041979/2000000000) := cos_encl2 _ (167/256) (isub (7928017047/10000000000) (1593041979/2000000000) (imul_nn (496662179/625000000) (3973316039/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-18577817/10000000000) (18577817/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (30230789/50000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6094825037/10000000000) := sin_encl2 _ (167/256) (iadd (30230789/50000000) (6094825037/10000000000) (imul_nn (1517619301/2500000000) (6070505633/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-6079851/2500000000) (6079851/2500000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2772783183/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5632255259/10000000000) := imul_nn (2772783183/5000000000) (5632255259/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2114612591/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (430969313/1000000000) := imul_nn (2114612591/5000000000) (430969313/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (7772783183/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15632255259/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2114612591/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (430969313/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (269707/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272245/262144) := imul_nn (269707/262144) (272245/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2117/2048) (1269/262144) (by norm_num) hx3
  have hc3 : (1268713707/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5158099337/10000000000) := cos_encl2 _ (2117/2048) (isub (1268713707/2500000000) (5158099337/10000000000) (imul_nn (5116447107/10000000000) (2558253529/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-41592279/10000000000) (41592279/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8567066573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4308351871/5000000000) := sin_encl2 _ (2117/2048) (iadd (8567066573/10000000000) (4308351871/5000000000) (imul_nn (8591834821/10000000000) (4295967747/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-3096031/1250000000) (3096031/1250000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (360012749/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (297803091/1000000000) := imul_nn (360012749/1250000000) (297803091/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2431008013/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4974857677/10000000000) := imul_nn (2431008013/5000000000) (4974857677/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9212834179/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18610286169/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1136405151/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9284550807/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1361647/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1374481/1048576) := imul_nn (1361647/1048576) (1374481/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (167/128) (6417/1048576) (by norm_num) hx4
  have hc4 : (2570699799/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2688835503/10000000000) := cos_encl2 _ (167/128) (isub (2570699799/10000000000) (2688835503/10000000000) (imul_nn (657435757/2500000000) (1314896137/5000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-59043229/10000000000) (59043229/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9631740677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9664108571/10000000000) := sin_encl2 _ (167/128) (iadd (9631740677/10000000000) (9664108571/10000000000) (imul_nn (9647834291/10000000000) (9648014957/10000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-8046807/5000000000) (8046807/5000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1257807129/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1344418073/10000000000) := imul_nn (1257807129/10000000000) (1344418073/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4712674773/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2416027719/5000000000) := imul_nn (4712674773/10000000000) (2416027719/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (19683475487/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9977352121/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13803915981/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2823321249/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1580823/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1595625/1048576) := imul_nn (1580823/1048576) (1595625/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1551/1024) (7401/1048576) (by norm_num) hx5
  have hc5 : (490699733/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (631654131/10000000000) := cos_encl2 _ (1551/1024) (isub (490699733/10000000000) (631654131/10000000000) (imul_nn (280584971/5000000000) (280591961/5000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-70470209/10000000000) (70470209/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9980031601/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9988202131/10000000000) := sin_encl2 _ (1551/1024) (iadd (9980031601/10000000000) (9988202131/10000000000) (imul_nn (4991996259/5000000000) (4992120607/5000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-3960917/10000000000) (3960917/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (213997783/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (11299377/400000000) := imul_nn (213997783/10000000000) (11299377/400000000) hp5 hc5 (by norm_num)
  have hi5 : (1088091401/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4466861521/10000000000) := imul_nn (1088091401/2500000000) (4466861521/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1989747327/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20237188667/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3631256317/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9291733883/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (879911/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (888025/524288) := imul_nn (879911/524288) (888025/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3453/2048) (4057/524288) (by norm_num) hx6
  have hc6 : (-19167301/156250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1072937051/10000000000) := cos_encl2 _ (3453/2048) (isub (-19167301/156250000) (-1072937051/10000000000) (imul_py (-1149839371/10000000000) (-71862809/625000000) pt25.1 hd6.1 (by norm_num)) (imul_px (-76867893/10000000000) (76867893/10000000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1984895703/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9942571099/10000000000) := sin_encl2 _ (3453/2048) (iadd (1984895703/2000000000) (9942571099/10000000000) (imul_nn (9933376103/10000000000) (9933673511/10000000000) pt25.2 hd6.1 (by norm_num)) (imul_nx (-2224397/2500000000) (2224397/2500000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-125200327/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-85186319/2000000000) := imul_px (-125200327/2500000000) (-85186319/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (1969896073/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4059038987/10000000000) := imul_nn (1969896073/5000000000) (4059038987/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9698335981/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1238203567/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22096073731/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22642506753/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (1911151/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1928849/1048576) := imul_nn (1911151/1048576) (1928849/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (1875/1024) (8849/1048576) (by norm_num) hx7
  have hc7 : (-663712717/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-249166191/1000000000) := cos_encl2 _ (1875/1024) (isub (-663712717/2500000000) (-249166191/1000000000) (imul_py (-1286651103/5000000000) (-643302643/2500000000) pt26.1 hd7.1 (by norm_num)) (imul_px (-40774331/5000000000) (40774331/5000000000) pt26.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (4820587451/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9684951527/10000000000) := sin_encl2 _ (1875/1024) (iadd (4820587451/5000000000) (9684951527/10000000000) (imul_nn (1932578233/2000000000) (150988051/156250000) pt26.2 hd7.1 (by norm_num)) (imul_nx (-21716263/10000000000) (21716263/10000000000) pt26.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1003439689/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-456778109/5000000000) := imul_px (-1003439689/10000000000) (-456778109/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (883722953/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (457571123/1250000000) := imul_nn (883722953/2500000000) (457571123/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (18393232273/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9448850427/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (25630965543/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26303075737/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (2041959/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2061209/1048576) := imul_nn (2041959/1048576) (2061209/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (4007/2048) (9625/1048576) (by norm_num) hx8
  have hc8 : (-24047227/62500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3677305543/10000000000) := cos_encl2 _ (4007/2048) (isub (-24047227/62500000) (-3677305543/10000000000) (imul_py (-1881255093/5000000000) (-3762351677/10000000000) pt27.1 hd8.1 (by norm_num)) (imul_px (-42523067/5000000000) (42523067/5000000000) pt27.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (9230250821/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (9299714177/10000000000) := sin_encl2 _ (4007/2048) (iadd (9230250821/10000000000) (9299714177/10000000000) (imul_nn (1158098417/1250000000) (4632588831/5000000000) pt27.2 hd8.1 (by norm_num)) (imul_nx (-6907303/2000000000) (6907303/2000000000) pt27.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1360317133/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-78659971/625000000) := imul_px (-1360317133/10000000000) (-78659971/625000000) hp8 hc8 (by norm_num)
  have hi8 : (3159057647/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (3287946809/10000000000) := imul_nn (3159057647/10000000000) (3287946809/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (851645757/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (8819570659/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2879002319/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (14795511273/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp29 rp30 h1 h2
  have hx9 : (269707/131072) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (272245/131072) := imul_nn (269707/131072) (272245/131072) hT hL9 (by norm_num)
  have hd9 := dtrig _ (2117/1024) (1269/131072) (by norm_num) hx9
  have hc9 : (-4849393981/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4678924941/10000000000) := cos_encl2 _ (2117/1024) (isub (-4849393981/10000000000) (-4678924941/10000000000) (imul_py (-4764271107/10000000000) (-952809563/2000000000) pt28.1 hd9.1 (by norm_num)) (imul_px (-42561437/5000000000) (42561437/5000000000) pt28.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (4372800699/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (8838265971/10000000000) := sin_encl2 _ (2117/1024) (iadd (4372800699/5000000000) (8838265971/10000000000) (imul_nn (175834553/200000000) (8792139719/10000000000) pt28.2 hd9.1 (by norm_num)) (imul_nx (-11531563/2500000000) (11531563/2500000000) pt28.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-202058179/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-753502337/5000000000) := imul_px (-202058179/1250000000) (-753502337/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (1408407097/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (1473045031/5000000000) := imul_nn (1408407097/5000000000) (1473045031/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (3854112427/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (4033034161/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (3950854673/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1016784769/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-4033034161/5000000000) (-7467342827/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (5921343441/2000000000) (30757739263/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-1818523611/1250000000) (-6781521033/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1398491999/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (972735437/1000000000) := iadd (1398491999/2000000000) (972735437/1000000000) (iadd (21540648883/10000000000) (5822599109/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14440877499/10000000000) (7624955211/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1016784769/625000000) (-15309561857/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (12675663873/5000000000) (13257405279/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1617814399/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (308356949/500000000) := isub (1617814399/5000000000) (308356949/500000000) (isub (7437609839/2500000000) (15759233363/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1398491999/2000000000)^2 ≤ PRe 9 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1617814399/5000000000)^2 ≤ PIm 9 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 9 σ t (1/2) (33/64) (121/128) (699051/2097152) (1398491999/2000000000) (1617814399/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (297/320) ≤ t) (h4 : t ≤ (1199/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (1199/1280) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (674577/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (681199/1048576) := imul_nn (674577/1048576) (681199/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (331/512) (3311/1048576) (by norm_num) hx2
  have hc2 : (3981502033/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (40005429/50000000) := cos_encl2 _ (331/512) (isub (3981502033/5000000000) (40005429/50000000) (imul_nn (1995506259/2500000000) (798206483/1000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1902097/1000000000) (1902097/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (599860507/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (756130461/1250000000) := sin_encl2 _ (331/512) (iadd (599860507/1000000000) (756130461/1250000000) (imul_nn (6023809363/10000000000) (1204767879/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-25204293/10000000000) (25204293/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2755019409/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5596679593/10000000000) := imul_nn (2755019409/5000000000) (5596679593/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (810696/1953125) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (846249127/2000000000) := imul_nn (810696/1953125) (846249127/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (7755019409/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15596679593/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (810696/1953125) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (846249127/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (269793/262144) := imul_nn (267295/262144) (269793/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1049/1024) (1249/262144) (by norm_num) hx3
  have hc3 : (1288807061/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5236704913/10000000000) := cos_encl2 _ (1049/1024) (isub (1288807061/2500000000) (5236704913/10000000000) (imul_nn (5195937089/10000000000) (1298999017/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8141769/2000000000) (8141769/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519245233/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2142213863/2500000000) := sin_encl2 _ (1049/1024) (iadd (8519245233/10000000000) (2142213863/2500000000) (imul_nn (2136000463/2500000000) (8544098833/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-24756619/10000000000) (24756619/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (143796107/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2971957363/10000000000) := imul_nn (143796107/500000000) (2971957363/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2376294979/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1215758453/2500000000) := imul_nn (2376294979/5000000000) (1215758453/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (9192980479/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4642159239/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4451676739/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9094279447/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (84305/65536) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (85103/65536) := imul_nn (84305/65536) (85103/65536) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2647/2048) (399/65536) (by norm_num) hx4
  have hc4 : (134438817/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1402953407/5000000000) := cos_encl2 _ (2647/2048) (isub (134438817/500000000) (1402953407/5000000000) (imul_nn (2747316117/10000000000) (2747367037/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-58539777/10000000000) (58539777/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (2399572523/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192638433/200000000) := sin_encl2 _ (2647/2048) (iadd (2399572523/2500000000) (192638433/200000000) (imul_nn (9615016769/10000000000) (9615194973/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16726677/10000000000) (16726677/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (643695057/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1372891439/10000000000) := imul_nn (643695057/5000000000) (1372891439/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (2297837793/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (294547887/625000000) := imul_nn (2297837793/5000000000) (294547887/625000000) hp4 hs4 (by norm_num)
  have hS4 : (614792221/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3988305679/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1687378633/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13807045639/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (195741/131072) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (197603/131072) := imul_nn (195741/131072) (197603/131072) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3073/2048) (931/131072) (by norm_num) hx5
  have hc5 : (631629451/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (77335553/1000000000) := cos_encl2 _ (3073/2048) (isub (631629451/10000000000) (77335553/1000000000) (imul_nn (702483629/10000000000) (87812669/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-35427089/5000000000) (35427089/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9970052591/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4990141959/5000000000) := sin_encl2 _ (3073/2048) (iadd (9970052591/10000000000) (4990141959/5000000000) (imul_nn (1995008487/2000000000) (4987647037/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-1247461/2500000000) (1247461/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (268617549/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (168633149/5000000000) := imul_nn (268617549/10000000000) (168633149/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4240035191/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (544059827/1250000000) := imul_nn (4240035191/10000000000) (544059827/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (19941968621/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20278794693/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3547812851/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3631904851/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp39 rp40 h1 h2
  have hx6 : (1743757/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1760371/1048576) := imul_nn (1743757/1048576) (1760371/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (1711/1024) (8307/1048576) (by norm_num) hx6
  have hc6 : (-1078175307/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-920493667/10000000000) := cos_encl2 _ (1711/1024) (isub (-1078175307/10000000000) (-920493667/10000000000) (imul_py (-124918771/1250000000) (-499659403/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-78825139/10000000000) (78825139/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9941710401/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4978928343/5000000000) := sin_encl2 _ (1711/1024) (iadd (9941710401/10000000000) (4978928343/5000000000) (imul_nn (4974813713/5000000000) (9949939661/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-316681/400000000) (316681/400000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-214005693/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-71065333/2000000000) := imul_px (-214005693/5000000000) (-71065333/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (119927319/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (395304549/1000000000) := imul_nn (119927319/312500000) (395304549/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (3902791447/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4980867007/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21576738463/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4422513949/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-9650429827/10000000000) (-9147167453/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (4005182077/2000000000) (20713258691/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-642017079/2500000000) (-213195999/1000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3903706121/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (589633203/625000000) := iadd (3903706121/5000000000) (589633203/625000000) (iadd (5187740279/5000000000) (5783045619/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9055695779/5000000000) (18662686067/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10710775971/10000000000) (-5057048077/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (359781957/156250000) (1185913647/500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (1126803693/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (634741679/1000000000) := isub (1126803693/2500000000) (634741679/1000000000) (isub (882046491/312500000) (14686731019/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3903706121/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1126803693/2500000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (1199/1280) (3330089/8388608) (3903706121/5000000000) (1126803693/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1199/1280) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1199/1280) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (680823/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (687241/1048576) := imul_nn (680823/1048576) (687241/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (167/256) (3209/1048576) (by norm_num) hx2
  have hc2 : (7928017047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1593041979/2000000000) := cos_encl2 _ (167/256) (isub (7928017047/10000000000) (1593041979/2000000000) (imul_nn (496662179/625000000) (3973316039/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_px (-18577817/10000000000) (18577817/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (30230789/50000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6094825037/10000000000) := sin_encl2 _ (167/256) (iadd (30230789/50000000) (6094825037/10000000000) (imul_nn (1517619301/2500000000) (6070505633/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-6079851/2500000000) (6079851/2500000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5485829383/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1114316951/2000000000) := imul_nn (5485829383/10000000000) (1114316951/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (209183393/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4263269231/10000000000) := imul_nn (209183393/500000000) (4263269231/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15485829383/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3114316951/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (209183393/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4263269231/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (269707/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272245/262144) := imul_nn (269707/262144) (272245/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2117/2048) (1269/262144) (by norm_num) hx3
  have hc3 : (1268713707/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5158099337/10000000000) := cos_encl2 _ (2117/2048) (isub (1268713707/2500000000) (5158099337/10000000000) (imul_nn (5116447107/10000000000) (2558253529/5000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-41592279/10000000000) (41592279/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8567066573/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4308351871/5000000000) := sin_encl2 _ (2117/2048) (iadd (8567066573/10000000000) (4308351871/5000000000) (imul_nn (8591834821/10000000000) (4295967747/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-3096031/1250000000) (3096031/1250000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2831084613/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (731836697/2500000000) := imul_nn (2831084613/10000000000) (731836697/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4779267817/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (61127361/125000000) := imul_nn (4779267817/10000000000) (61127361/125000000) hp3 hs3 (by norm_num)
  have hS3 : (4579228499/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18498931543/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8962935677/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9153458111/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (1361647/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1374481/1048576) := imul_nn (1361647/1048576) (1374481/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (167/128) (6417/1048576) (by norm_num) hx4
  have hc4 : (2570699799/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2688835503/10000000000) := cos_encl2 _ (167/128) (isub (2570699799/10000000000) (2688835503/10000000000) (imul_nn (657435757/2500000000) (1314896137/5000000000) pt23.1 hd4.1 (by norm_num)) (imul_px (-59043229/10000000000) (59043229/10000000000) pt23.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9631740677/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9664108571/10000000000) := sin_encl2 _ (167/128) (iadd (9631740677/10000000000) (9664108571/10000000000) (imul_nn (9647834291/10000000000) (9648014957/10000000000) pt23.2 hd4.1 (by norm_num)) (imul_px (-8046807/5000000000) (8046807/5000000000) pt23.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1230854891/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (82225629/625000000) := imul_nn (1230854891/10000000000) (82225629/625000000) hp4 hc4 (by norm_num)
  have hi4 : (18014421/39062500) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (591064351/1250000000) := imul_nn (18014421/39062500) (591064351/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (19547768887/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19814541607/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13574627453/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13881972919/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (1580823/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1595625/1048576) := imul_nn (1580823/1048576) (1595625/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1551/1024) (7401/1048576) (by norm_num) hx5
  have hc5 : (490699733/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (631654131/10000000000) := cos_encl2 _ (1551/1024) (isub (490699733/10000000000) (631654131/10000000000) (imul_nn (280584971/5000000000) (280591961/5000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-70470209/10000000000) (70470209/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9980031601/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9988202131/10000000000) := sin_encl2 _ (1551/1024) (iadd (9980031601/10000000000) (9988202131/10000000000) (imul_nn (4991996259/5000000000) (4992120607/5000000000) pt24.2 hd5.1 (by norm_num)) (imul_px (-3960917/10000000000) (3960917/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (104341683/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (68867307/2500000000) := imul_nn (104341683/5000000000) (68867307/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1061069759/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (435593181/1000000000) := imul_nn (1061069759/2500000000) (435593181/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (19756452253/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4018002167/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17818906489/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18237904729/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp39 rp40 h1 h2
  have hx6 : (879911/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (888025/524288) := imul_nn (879911/524288) (888025/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3453/2048) (4057/524288) (by norm_num) hx6
  have hc6 : (-19167301/156250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1072937051/10000000000) := cos_encl2 _ (3453/2048) (isub (-19167301/156250000) (-1072937051/10000000000) (imul_py (-1149839371/10000000000) (-71862809/625000000) pt25.1 hd6.1 (by norm_num)) (imul_px (-76867893/10000000000) (76867893/10000000000) pt25.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1984895703/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9942571099/10000000000) := sin_encl2 _ (3453/2048) (iadd (1984895703/2000000000) (9942571099/10000000000) (imul_nn (9933376103/10000000000) (9933673511/10000000000) pt25.2 hd6.1 (by norm_num)) (imul_nx (-2224397/2500000000) (2224397/2500000000) pt25.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-486975237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-414172479/10000000000) := imul_px (-486975237/10000000000) (-414172479/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1915511199/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (789395491/2000000000) := imul_nn (1915511199/5000000000) (789395491/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2408684627/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4918959589/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21649928887/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2773110273/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2382621051/2500000000) (-9032567351/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (5069973581/2500000000) (524291161/250000000) hT hI6 (by norm_num)
  have e3 := icmul (-1460925711/5000000000) (-1242517437/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3913779349/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (1890808843/2000000000) := iadd (3913779349/5000000000) (1890808843/2000000000) (iadd (268735253/250000000) (11939079089/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18050080423/10000000000) (9299907973/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2686450577/2500000000) (-2029680833/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (5746533597/2500000000) (2368186473/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2258309929/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3179741933/5000000000) := isub (2258309929/5000000000) (3179741933/5000000000) (isub (7049621147/2500000000) (14672809127/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3913779349/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2258309929/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (121/128) (3330089/8388608) (3913779349/5000000000) (2258309929/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (121/128) ≤ t) (h4 : t ≤ (1221/1280)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (1221/1280) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (171759/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173329/262144) := imul_nn (171759/262144) (173329/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (337/512) (785/262144) (by norm_num) hx2
  have hc2 : (7892573553/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (991155497/1250000000) := cos_encl2 _ (337/512) (isub (7892573553/10000000000) (991155497/1250000000) (imul_nn (7910891029/10000000000) (15821853/20000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-4579369/2500000000) (4579369/2500000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5950436/9765625) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3070326511/5000000000) := sin_encl2 _ (337/512) (iadd (5950436/9765625) (3070326511/5000000000) (imul_nn (6116936029/10000000000) (6116963457/10000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-4737913/2000000000) (4737913/2000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1110150201/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1401705877/2500000000) := imul_nn (1110150201/2000000000) (1401705877/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4285306143/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4342098417/10000000000) := imul_nn (4285306143/10000000000) (4342098417/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3110150201/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3901705877/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4285306143/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4342098417/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1088979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1099309/1048576) := imul_nn (1088979/1048576) (1099309/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2137/2048) (5165/1048576) (by norm_num) hx3
  have hc3 : (997946423/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (317182777/625000000) := cos_encl2 _ (2137/2048) (isub (997946423/2000000000) (317182777/625000000) (imul_nn (1258074437/2500000000) (5032358799/10000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-42565633/10000000000) (42565633/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (538537377/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8666278927/10000000000) := sin_encl2 _ (2137/2048) (iadd (538537377/625000000) (8666278927/10000000000) (imul_nn (4320693031/5000000000) (8641490897/10000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-2478803/1000000000) (2478803/1000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (571240507/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1465004921/5000000000) := imul_nn (571240507/2000000000) (1465004921/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4932278643/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1250869983/2500000000) := imul_nn (4932278643/10000000000) (1250869983/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (920347677/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (370736667/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4608792393/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9345578349/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp48 rp49 h1 h2
  have hx4 : (171759/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (173329/131072) := imul_nn (171759/131072) (173329/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (337/256) (785/131072) (by norm_num) hx4
  have hc4 : (1229271599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2574514897/10000000000) := cos_encl2 _ (337/256) (isub (1229271599/5000000000) (2574514897/10000000000) (imul_nn (31456331/125000000) (503310323/2000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-28981641/5000000000) (28981641/5000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (966292427/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9693241477/10000000000) := sin_encl2 _ (337/256) (iadd (966292427/1000000000) (9693241477/10000000000) (imul_nn (4838998043/5000000000) (9678169661/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-1883977/1250000000) (1883977/1250000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (304007401/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (321814439/2500000000) := imul_nn (304007401/2500000000) (321814439/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2389708261/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (969324379/2000000000) := imul_nn (2389708261/5000000000) (969324379/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2452872893/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9912045553/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3499250327/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3548050061/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (797645/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (804915/524288) := imul_nn (797645/524288) (804915/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1565/1024) (3635/524288) (by norm_num) hx5
  have hc5 : (177676317/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (493902017/10000000000) := cos_encl2 _ (1565/1024) (isub (177676317/5000000000) (493902017/10000000000) (imul_nn (212311111/5000000000) (424632429/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-17317397/2500000000) (17317397/2500000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9987796099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1998784873/2000000000) := sin_encl2 _ (1565/1024) (iadd (9987796099/10000000000) (1998784873/2000000000) (imul_nn (4995370083/5000000000) (4995490149/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-2944067/10000000000) (2944067/10000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (156932797/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (220879783/10000000000) := imul_nn (156932797/10000000000) (220879783/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (22054329/50000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2234710291/5000000000) := imul_nn (22054329/50000000) (2234710291/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (19779915941/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20044970889/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4601966777/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9330810413/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp54 rp55 h1 h2
  have hx6 : (1776049/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1792591/1048576) := imul_nn (1776049/1048576) (1792591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3485/2048) (8271/1048576) (by norm_num) hx6
  have hc6 : (-1383110303/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1226661793/10000000000) := cos_encl2 _ (3485/2048) (isub (-1383110303/10000000000) (-1226661793/10000000000) (imul_py (-652453173/5000000000) (-5219463/40000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-78203957/10000000000) (78203957/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1980778819/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9924788313/10000000000) := sin_encl2 _ (3485/2048) (iadd (1980778819/2000000000) (9924788313/10000000000) (imul_nn (2478546747/2500000000) (495724771/500000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-10292893/10000000000) (10292893/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-564652603/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-493821197/10000000000) := imul_px (-564652603/10000000000) (-493821197/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (1993521307/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (4051779193/10000000000) := imul_nn (1993521307/5000000000) (4051779193/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9607631669/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4887787423/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11197454861/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (22713400019/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp57 rp58 h1 h2
  have hx7 : (120527/65536) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (121649/65536) := imul_nn (120527/65536) (121649/65536) hT hL7 (by norm_num)
  have hd7 := dtrig _ (473/256) (561/65536) (by norm_num) hx7
  have hc7 : (-175981687/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-106036917/400000000) := cos_encl2 _ (473/256) (isub (-175981687/625000000) (-106036917/400000000) (imul_py (-341670629/1250000000) (-546652977/2000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-2058549/250000000) (2058549/250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (9595434237/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2410645717/2500000000) := sin_encl2 _ (473/256) (iadd (9595434237/10000000000) (2410645717/2500000000) (imul_nn (601177021/625000000) (9619184769/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-23398099/10000000000) (23398099/10000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-266059403/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-493418699/5000000000) := imul_px (-266059403/2500000000) (-493418699/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1786006917/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (364455513/1000000000) := imul_nn (1786006917/5000000000) (364455513/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (9075512863/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (9282156147/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (6491730889/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (26357955149/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-9282156147/10000000000) (-4466853987/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (1534178589/625000000) (12571509077/5000000000) hT hI7 (by norm_num)
  have e3 := icmul (-1862415821/2500000000) (-3453930893/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (7815037993/10000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (4650724197/5000000000) := iadd (7815037993/10000000000) (4650724197/5000000000) (iadd (15264701277/10000000000) (810465509/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8579195753/5000000000) (708344541/400000000) hT hS7 (by norm_num)
  have f2 := imul_py (-527159103/400000000) (-12780595187/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (12502048419/5000000000) (2551188591/1000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4427100783/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (2941747131/5000000000) := isub (4427100783/10000000000) (2941747131/5000000000) (isub (29938986693/10000000000) (308875911/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7815037993/10000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4427100783/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (65/128) (1221/1280) (3170597/8388608) (7815037993/10000000000) (4427100783/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (121/128) ≤ t) (h4 : t ≤ (1221/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (1221/1280) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2 : (171759/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173329/262144) := imul_nn (171759/262144) (173329/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (337/512) (785/262144) (by norm_num) hx2
  have hc2 : (7892573553/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (991155497/1250000000) := cos_encl2 _ (337/512) (isub (7892573553/10000000000) (991155497/1250000000) (imul_nn (7910891029/10000000000) (15821853/20000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-4579369/2500000000) (4579369/2500000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5950436/9765625) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3070326511/5000000000) := sin_encl2 _ (337/512) (iadd (5950436/9765625) (3070326511/5000000000) (imul_nn (6116936029/10000000000) (6116963457/10000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-4737913/2000000000) (4737913/2000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5520774007/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5576543231/10000000000) := imul_nn (5520774007/10000000000) (5576543231/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2131081609/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (431864843/1000000000) := imul_nn (2131081609/5000000000) (431864843/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (15520774007/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15576543231/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2131081609/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (431864843/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3 : (1088979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1099309/1048576) := imul_nn (1088979/1048576) (1099309/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2137/2048) (5165/1048576) (by norm_num) hx3
  have hc3 : (997946423/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (317182777/625000000) := cos_encl2 _ (2137/2048) (isub (997946423/2000000000) (317182777/625000000) (imul_nn (1258074437/2500000000) (5032358799/10000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-42565633/10000000000) (42565633/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (538537377/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8666278927/10000000000) := sin_encl2 _ (2137/2048) (iadd (538537377/625000000) (8666278927/10000000000) (imul_nn (4320693031/5000000000) (8641490897/10000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-2478803/1000000000) (2478803/1000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (353974101/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (580993899/2000000000) := imul_nn (353974101/1250000000) (580993899/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2445063159/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4960719367/10000000000) := imul_nn (2445063159/5000000000) (4960719367/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3670513363/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9240756363/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (35751131/39062500) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9279367797/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4 : (171759/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (173329/131072) := imul_nn (171759/131072) (173329/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (337/256) (785/131072) (by norm_num) hx4
  have hc4 : (1229271599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2574514897/10000000000) := cos_encl2 _ (337/256) (isub (1229271599/5000000000) (2574514897/10000000000) (imul_nn (31456331/125000000) (503310323/2000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-28981641/5000000000) (28981641/5000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (966292427/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9693241477/10000000000) := sin_encl2 _ (337/256) (iadd (966292427/1000000000) (9693241477/10000000000) (imul_nn (4838998043/5000000000) (9678169661/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-1883977/1250000000) (1883977/1250000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1202930487/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (254678317/2000000000) := imul_nn (1202930487/10000000000) (254678317/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (945586493/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4794414723/10000000000) := imul_nn (945586493/2000000000) (4794414723/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9777748651/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19754904311/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13880222001/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (351844563/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5 : (797645/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (804915/524288) := imul_nn (797645/524288) (804915/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1565/1024) (3635/524288) (by norm_num) hx5
  have hc5 : (177676317/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (493902017/10000000000) := cos_encl2 _ (1565/1024) (isub (177676317/5000000000) (493902017/10000000000) (imul_nn (212311111/5000000000) (424632429/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-17317397/2500000000) (17317397/2500000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9987796099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1998784873/2000000000) := sin_encl2 _ (1565/1024) (iadd (9987796099/10000000000) (1998784873/2000000000) (imul_nn (4995370083/5000000000) (4995490149/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-2944067/10000000000) (2944067/10000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (19371489/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (21811989/1000000000) := imul_nn (19371489/1250000000) (21811989/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (4355751759/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2206787589/5000000000) := imul_nn (4355751759/10000000000) (2206787589/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (9855234607/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19973024201/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (28493709/15625000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9243678849/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6 : (1776049/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1792591/1048576) := imul_nn (1776049/1048576) (1792591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3485/2048) (8271/1048576) (by norm_num) hx6
  have hc6 : (-1383110303/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1226661793/10000000000) := cos_encl2 _ (3485/2048) (isub (-1383110303/10000000000) (-1226661793/10000000000) (imul_py (-652453173/5000000000) (-5219463/40000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-78203957/10000000000) (78203957/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1980778819/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9924788313/10000000000) := sin_encl2 _ (3485/2048) (iadd (1980778819/2000000000) (9924788313/10000000000) (imul_nn (2478546747/2500000000) (495724771/500000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-10292893/10000000000) (10292893/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-69600449/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-24347841/500000000) := imul_px (-69600449/1250000000) (-24347841/500000000) hp6 hc6 (by norm_num)
  have hi6 : (19658103/50000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1997728513/5000000000) := imul_nn (19658103/50000000) (1997728513/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (9576832811/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19486067381/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (554189859/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5620703681/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-959079879/1000000000) (-1855511357/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (20955304043/10000000000) (21446497483/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-208801347/625000000) (-73043523/250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (8023683701/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4623599889/5000000000) := iadd (8023683701/10000000000) (4623599889/5000000000) (iadd (11364505253/10000000000) (6084470349/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18106199533/10000000000) (18587881463/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2766440093/2500000000) (-5368714259/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (58974309/25000000) (5993185539/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (974177179/2000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1212783647/2000000000) := isub (974177179/2000000000) (1212783647/2000000000) (isub (28843628051/10000000000) (5930728367/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8023683701/10000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (974177179/2000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (65/128) (33/64) (1221/1280) (6754063/16777216) (8023683701/10000000000) (974177179/2000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1221/1280) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1221/1280) ≤ t ∧ t ≤ (77/80) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp42 rp43 h1 h2
  have hx2 : (346539/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/524288) := imul_nn (346539/524288) (349781/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (85/128) (1621/524288) (by norm_num) hx2
  have hc2 : (7855856189/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947002407/5000000000) := cos_encl2 _ (85/128) (isub (7855856189/10000000000) (3947002407/5000000000) (imul_nn (7874911681/10000000000) (3937474661/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-4763873/2500000000) (4763873/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6138833949/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (193361223/312500000) := sin_encl2 _ (85/128) (iadd (6138833949/10000000000) (193361223/312500000) (imul_nn (6163181813/10000000000) (770401409/1250000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-3043483/1250000000) (3043483/1250000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5524928129/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5581905651/10000000000) := imul_nn (5524928129/10000000000) (5581905651/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4317367267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (546908257/1250000000) := imul_nn (4317367267/10000000000) (546908257/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (15524928129/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15581905651/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4317367267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (546908257/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp45 rp46 h1 h2
  have hx3 : (1098879/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1108865/1048576) := imul_nn (1098879/1048576) (1108865/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (539/512) (4993/1048576) (by norm_num) hx3
  have hc3 : (1227637119/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4993341991/10000000000) := cos_encl2 _ (539/512) (isub (1227637119/2500000000) (4993341991/10000000000) (imul_nn (4951917163/10000000000) (618996663/1250000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-41368687/10000000000) (41368687/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1732825397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8711385061/10000000000) := sin_encl2 _ (539/512) (iadd (1732825397/2000000000) (8711385061/10000000000) (imul_nn (1085963347/1250000000) (868780527/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-23579791/10000000000) (23579791/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2810876553/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (360363523/1250000000) := imul_nn (2810876553/10000000000) (360363523/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (4959484977/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2514760989/5000000000) := imul_nn (4959484977/10000000000) (2514760989/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9167902341/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3692962767/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2319213061/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4702394017/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp48 rp49 h1 h2
  have hx4 : (346539/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (349781/262144) := imul_nn (346539/262144) (349781/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (85/64) (1621/262144) (by norm_num) hx4
  have hc4 : (2342895009/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (153936861/625000000) := cos_encl2 _ (85/64) (isub (2342895009/10000000000) (153936861/625000000) (imul_nn (2402919421/10000000000) (600741341/2500000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-15006103/2500000000) (15006103/2500000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1211493833/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (121523179/125000000) := sin_encl2 _ (85/64) (iadd (1211493833/1250000000) (121523179/125000000) (imul_nn (9706809699/10000000000) (1941399057/2000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-2971807/2000000000) (2971807/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (289707101/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (615747591/5000000000) := imul_nn (289707101/2500000000) (615747591/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4793773379/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4860928319/10000000000) := imul_nn (4793773379/10000000000) (4860928319/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (9747316543/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19696309017/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (14070625623/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14265716353/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5 : (1609459/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1624333/1048576) := imul_nn (1609459/1048576) (1624333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1579/1024) (7437/1048576) (by norm_num) hx5
  have hc5 : (217098981/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (44862113/1250000000) := cos_encl2 _ (1579/1024) (isub (217098981/10000000000) (44862113/1250000000) (imul_nn (3599929/125000000) (57600313/2000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-70895339/10000000000) (70895339/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9993557837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499894727/500000000) := sin_encl2 _ (1579/1024) (iadd (9993557837/10000000000) (499894727/500000000) (imul_nn (4997800241/5000000000) (1999170379/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_px (-408529/2000000000) (408529/2000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (95876453/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (80251819/5000000000) := imul_nn (95876453/10000000000) (80251819/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (4413410331/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4471196099/10000000000) := imul_nn (4413410331/10000000000) (4471196099/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (19590509539/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (3971362531/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (9242017977/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4684228113/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp54 rp55 h1 h2
  have hx6 : (896021/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (904171/524288) := imul_nn (896021/524288) (904171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (879/512) (4075/524288) (by norm_num) hx6
  have hc6 : (-153172159/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1377882577/10000000000) := cos_encl2 _ (879/512) (isub (-153172159/1000000000) (-1377882577/10000000000) (imul_py (-181853007/1250000000) (-1454780111/10000000000) pt73.1 hd6.1 (by norm_num)) (imul_px (-38448767/5000000000) (38448767/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9882002007/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9904915931/10000000000) := sin_encl2 _ (879/512) (iadd (9882002007/10000000000) (9904915931/10000000000) (imul_nn (2473327387/2500000000) (989360839/1000000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-11307541/10000000000) (11307541/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-312661463/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-138674659/2500000000) := imul_px (-312661463/5000000000) (-138674659/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (795645889/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1010916581/2500000000) := imul_nn (795645889/2000000000) (1010916581/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (18965186613/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19302114019/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22462265399/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2847572347/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp57 rp58 h1 h2
  have hx7 : (1946383/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1964273/1048576) := imul_nn (1946383/1048576) (1964273/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3819/2048) (8945/1048576) (by norm_num) hx7
  have hc7 : (-23831963/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2815595697/10000000000) := cos_encl2 _ (3819/2048) (isub (-23831963/80000000) (-2815595697/10000000000) (imul_py (-362168531/1250000000) (-362155353/1250000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-81647127/10000000000) (81647127/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2386501293/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (59973661/62500000) := sin_encl2 _ (3819/2048) (iadd (2386501293/2500000000) (59973661/62500000) (imul_nn (478536067/500000000) (1196383699/1250000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-3089521/1250000000) (3089521/1250000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1125954843/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32754337/312500000) := imul_px (-1125954843/10000000000) (-32754337/312500000) hp7 hc7 (by norm_num)
  have hi7 : (22210083/62500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3626867479/10000000000) := imul_nn (22210083/62500000) (3626867479/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1783923177/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3650795047/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (26015878679/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5281489251/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-4563493809/5000000000) (-4390123443/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (24816709271/10000000000) (25417167021/10000000000) hT hI7 (by norm_num)
  have e3 := icmul (-7881683901/10000000000) (-229280359/312500000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (976004719/1250000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9299948647/10000000000) := iadd (976004719/1250000000) (9299948647/10000000000) (iadd (15689721653/10000000000) (3327384027/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (425423867/250000000) (4392362791/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1650465391/1250000000) (-12804690287/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (155470581/62500000) (25388072353/10000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (2216786307/5000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (1474470333/2500000000) := isub (2216786307/5000000000) (1474470333/2500000000) (isub (29821644967/10000000000) (7693293573/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (976004719/1250000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2216786307/5000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (1/2) (65/128) (77/80) (3170597/8388608) (976004719/1250000000) (2216786307/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1221/1280) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1221/1280) ≤ t ∧ t ≤ (77/80) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2 : (346539/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/524288) := imul_nn (346539/524288) (349781/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (85/128) (1621/524288) (by norm_num) hx2
  have hc2 : (7855856189/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947002407/5000000000) := cos_encl2 _ (85/128) (isub (7855856189/10000000000) (3947002407/5000000000) (imul_nn (7874911681/10000000000) (3937474661/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-4763873/2500000000) (4763873/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6138833949/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (193361223/312500000) := sin_encl2 _ (85/128) (iadd (6138833949/10000000000) (193361223/312500000) (imul_nn (6163181813/10000000000) (770401409/1250000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-3043483/1250000000) (3043483/1250000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1373772647/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5551759947/10000000000) := imul_nn (1373772647/2500000000) (5551759947/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (858810239/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4351636943/10000000000) := imul_nn (858810239/2000000000) (4351636943/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3873772647/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15551759947/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (858810239/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4351636943/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp61 rp62 h1 h2
  have hx3 : (1098879/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1108865/1048576) := imul_nn (1098879/1048576) (1108865/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (539/512) (4993/1048576) (by norm_num) hx3
  have hc3 : (1227637119/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4993341991/10000000000) := cos_encl2 _ (539/512) (isub (1227637119/2500000000) (4993341991/10000000000) (imul_nn (4951917163/10000000000) (618996663/1250000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-41368687/10000000000) (41368687/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1732825397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8711385061/10000000000) := sin_encl2 _ (539/512) (iadd (1732825397/2000000000) (8711385061/10000000000) (imul_nn (1085963347/1250000000) (868780527/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-23579791/10000000000) (23579791/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2786854191/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (22866163/80000000) := imul_nn (2786854191/10000000000) (22866163/80000000) hp3 hc3 (by norm_num)
  have hi3 : (245855007/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4986538853/10000000000) := imul_nn (245855007/500000000) (4986538853/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18281944779/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9205015161/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1842230267/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2334543949/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4 : (346539/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (349781/262144) := imul_nn (346539/262144) (349781/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (85/64) (1621/262144) (by norm_num) hx4
  have hc4 : (2342895009/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (153936861/625000000) := cos_encl2 _ (85/64) (isub (2342895009/10000000000) (153936861/625000000) (imul_nn (2402919421/10000000000) (600741341/2500000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-15006103/2500000000) (15006103/2500000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1211493833/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (121523179/125000000) := sin_encl2 _ (85/64) (iadd (1211493833/1250000000) (121523179/125000000) (imul_nn (9706809699/10000000000) (1941399057/2000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-2971807/2000000000) (2971807/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (57317273/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1218229679/10000000000) := imul_nn (57317273/500000000) (1218229679/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (474213467/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4808567041/10000000000) := imul_nn (474213467/1000000000) (4808567041/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19428290239/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19628260001/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2790657201/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14146742837/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5 : (1609459/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1624333/1048576) := imul_nn (1609459/1048576) (1624333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1579/1024) (7437/1048576) (by norm_num) hx5
  have hc5 : (217098981/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (44862113/1250000000) := cos_encl2 _ (1579/1024) (isub (217098981/10000000000) (44862113/1250000000) (imul_nn (3599929/125000000) (57600313/2000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-70895339/10000000000) (70895339/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9993557837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499894727/500000000) := sin_encl2 _ (1579/1024) (iadd (9993557837/10000000000) (499894727/500000000) (imul_nn (4997800241/5000000000) (1999170379/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_px (-408529/2000000000) (408529/2000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (94678471/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (31699629/2000000000) := imul_nn (94678471/10000000000) (31699629/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (871652899/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (441532851/1000000000) := imul_nn (871652899/2000000000) (441532851/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (1952296871/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9893379073/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (36623101/20000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18562071347/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6 : (896021/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (904171/524288) := imul_nn (896021/524288) (904171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (879/512) (4075/524288) (by norm_num) hx6
  have hc6 : (-153172159/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1377882577/10000000000) := cos_encl2 _ (879/512) (isub (-153172159/1000000000) (-1377882577/10000000000) (imul_py (-181853007/1250000000) (-1454780111/10000000000) pt73.1 hd6.1 (by norm_num)) (imul_px (-38448767/5000000000) (38448767/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9882002007/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9904915931/10000000000) := sin_encl2 _ (879/512) (iadd (9882002007/10000000000) (9904915931/10000000000) (imul_nn (2473327387/2500000000) (989360839/1000000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-11307541/10000000000) (11307541/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-308315281/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-54698803/1000000000) := imul_px (-308315281/5000000000) (-54698803/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (3922929939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3987456931/10000000000) := imul_nn (3922929939/10000000000) (3987456931/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (4726584537/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4809942529/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (22234480439/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11274764139/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-4734787177/5000000000) (-457887877/500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (165700077/78125000) (2712990121/1250000000) hT hI6 (by norm_num)
  have e3 := icmul (-924945843/2500000000) (-164096409/500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (804025213/1000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (579014703/625000000) := iadd (804025213/1000000000) (579014703/625000000) (iadd (5870017751/5000000000) (3136540857/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18034874123/10000000000) (18518278737/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-221971919/200000000) (-5384913231/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (11768789817/5000000000) (11962370793/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4879958999/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6079295053/10000000000) := isub (4879958999/10000000000) (6079295053/10000000000) (isub (5760940117/2000000000) (29616874687/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (804025213/1000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4879958999/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (65/128) (33/64) (77/80) (6754063/16777216) (804025213/1000000000) (4879958999/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (121/128) ≤ t) (h4 : t ≤ (1221/1280)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (1221/1280) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (171759/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (173329/262144) := imul_nn (171759/262144) (173329/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (337/512) (785/262144) (by norm_num) hx2
  have hc2 : (7892573553/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (991155497/1250000000) := cos_encl2 _ (337/512) (isub (7892573553/10000000000) (991155497/1250000000) (imul_nn (7910891029/10000000000) (15821853/20000000) pt41.1 hd2.1 (by norm_num)) (imul_px (-4579369/2500000000) (4579369/2500000000) pt41.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5950436/9765625) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3070326511/5000000000) := sin_encl2 _ (337/512) (iadd (5950436/9765625) (3070326511/5000000000) (imul_nn (6116936029/10000000000) (6116963457/10000000000) pt41.2 hd2.1 (by norm_num)) (imul_px (-4737913/2000000000) (4737913/2000000000) pt41.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5461304087/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2773213477/5000000000) := imul_nn (5461304087/10000000000) (2773213477/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2108125543/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4295325449/10000000000) := imul_nn (2108125543/5000000000) (4295325449/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15461304087/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7773213477/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2108125543/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4295325449/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (1088979/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1099309/1048576) := imul_nn (1088979/1048576) (1099309/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2137/2048) (5165/1048576) (by norm_num) hx3
  have hc3 : (997946423/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (317182777/625000000) := cos_encl2 _ (2137/2048) (isub (997946423/2000000000) (317182777/625000000) (imul_nn (1258074437/2500000000) (5032358799/10000000000) pt44.1 hd3.1 (by norm_num)) (imul_px (-42565633/10000000000) (42565633/10000000000) pt44.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (538537377/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8666278927/10000000000) := sin_encl2 _ (2137/2048) (iadd (538537377/625000000) (8666278927/10000000000) (imul_nn (4320693031/5000000000) (8641490897/10000000000) pt44.2 hd3.1 (by norm_num)) (imul_px (-2478803/1000000000) (2478803/1000000000) pt44.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1391798809/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2880143007/10000000000) := imul_nn (1391798809/5000000000) (2880143007/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4806899691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4918324003/10000000000) := imul_nn (4806899691/10000000000) (4918324003/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3648980341/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18426569961/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9023150777/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2303412363/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (171759/131072) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (173329/131072) := imul_nn (171759/131072) (173329/131072) hT hL4 (by norm_num)
  have hd4 := dtrig _ (337/256) (785/131072) (by norm_num) hx4
  have hc4 : (1229271599/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2574514897/10000000000) := cos_encl2 _ (337/256) (isub (1229271599/5000000000) (2574514897/10000000000) (imul_nn (31456331/125000000) (503310323/2000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-28981641/5000000000) (28981641/5000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (966292427/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9693241477/10000000000) := sin_encl2 _ (337/256) (iadd (966292427/1000000000) (9693241477/10000000000) (imul_nn (4838998043/5000000000) (9678169661/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-1883977/1250000000) (1883977/1250000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1177154143/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1259674571/10000000000) := imul_nn (1177154143/10000000000) (1259674571/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4626622527/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (296423071/625000000) := imul_nn (4626622527/10000000000) (296423071/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2427756981/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4921561133/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1706221663/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3489104647/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (797645/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (804915/524288) := imul_nn (797645/524288) (804915/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1565/1024) (3635/524288) (by norm_num) hx5
  have hc5 : (177676317/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (493902017/10000000000) := cos_encl2 _ (1565/1024) (isub (177676317/5000000000) (493902017/10000000000) (imul_nn (212311111/5000000000) (424632429/10000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-17317397/2500000000) (17317397/2500000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9987796099/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1998784873/2000000000) := sin_encl2 _ (1565/1024) (iadd (9987796099/10000000000) (1998784873/2000000000) (imul_nn (4995370083/5000000000) (4995490149/5000000000) pt50.2 hd5.1 (by norm_num)) (imul_px (-2944067/10000000000) (2944067/10000000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (75561671/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (215394471/10000000000) := imul_nn (75561671/5000000000) (215394471/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4247581099/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (108960683/250000000) := imul_nn (4247581099/10000000000) (108960683/250000000) hp5 hs5 (by norm_num)
  have hS5 : (1957317919/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19901639003/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17897354403/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4578711477/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp39 rp40 h1 h2
  have hx6 : (1776049/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1792591/1048576) := imul_nn (1776049/1048576) (1792591/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3485/2048) (8271/1048576) (by norm_num) hx6
  have hc6 : (-1383110303/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1226661793/10000000000) := cos_encl2 _ (3485/2048) (isub (-1383110303/10000000000) (-1226661793/10000000000) (imul_py (-652453173/5000000000) (-5219463/40000000) pt53.1 hd6.1 (by norm_num)) (imul_px (-78203957/10000000000) (78203957/10000000000) pt53.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1980778819/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9924788313/10000000000) := sin_encl2 _ (3485/2048) (iadd (1980778819/2000000000) (9924788313/10000000000) (imul_nn (2478546747/2500000000) (495724771/500000000) pt53.2 hd6.1 (by norm_num)) (imul_nx (-10292893/10000000000) (10292893/10000000000) pt53.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-549063731/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-11837823/250000000) := imul_px (-549063731/10000000000) (-11837823/250000000) hp6 hc6 (by norm_num)
  have hi6 : (955769113/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (492489761/1250000000) := imul_nn (955769113/2500000000) (492489761/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (19024115459/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19428126083/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4344086171/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5563690999/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2352624643/2500000000) (-8917554121/10000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (2566574349/1250000000) (21228958469/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-1647191193/5000000000) (-35513469/125000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3913856917/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2367581707/2500000000) := iadd (3913856917/5000000000) (2367581707/2500000000) (iadd (556104811/500000000) (3077851087/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (140497923/78125000) (18532610897/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-10779651311/10000000000) (-10181451963/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (2867307339/1250000000) (1477469283/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4525677579/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (796725437/1250000000) := isub (4525677579/10000000000) (796725437/1250000000) (isub (28165186107/10000000000) (458004097/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3913856917/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4525677579/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (33/64) (17/32) (1221/1280) (3330089/8388608) (3913856917/5000000000) (4525677579/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1221/1280) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  refine ⟨7, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1221/1280) ≤ t ∧ t ≤ (77/80) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2 : (346539/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/524288) := imul_nn (346539/524288) (349781/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (85/128) (1621/524288) (by norm_num) hx2
  have hc2 : (7855856189/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3947002407/5000000000) := cos_encl2 _ (85/128) (isub (7855856189/10000000000) (3947002407/5000000000) (imul_nn (7874911681/10000000000) (3937474661/5000000000) pt69.1 hd2.1 (by norm_num)) (imul_px (-4763873/2500000000) (4763873/2500000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6138833949/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (193361223/312500000) := sin_encl2 _ (85/128) (iadd (6138833949/10000000000) (193361223/312500000) (imul_nn (6163181813/10000000000) (770401409/1250000000) pt69.2 hd2.1 (by norm_num)) (imul_px (-3043483/1250000000) (3043483/1250000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5435897331/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5521777513/10000000000) := imul_nn (5435897331/10000000000) (5521777513/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (849559113/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4328135807/10000000000) := imul_nn (849559113/2000000000) (4328135807/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15435897331/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15521777513/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (849559113/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4328135807/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp33 rp34 h1 h2
  have hx3 : (1098879/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1108865/1048576) := imul_nn (1098879/1048576) (1108865/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (539/512) (4993/1048576) (by norm_num) hx3
  have hc3 : (1227637119/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4993341991/10000000000) := cos_encl2 _ (539/512) (isub (1227637119/2500000000) (4993341991/10000000000) (imul_nn (4951917163/10000000000) (618996663/1250000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-41368687/10000000000) (41368687/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1732825397/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8711385061/10000000000) := sin_encl2 _ (539/512) (iadd (1732825397/2000000000) (8711385061/10000000000) (imul_nn (1085963347/1250000000) (868780527/1000000000) pt70.2 hd3.1 (by norm_num)) (imul_px (-23579791/10000000000) (23579791/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1369711913/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (708460747/2500000000) := imul_nn (1369711913/5000000000) (708460747/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4833414437/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4943922831/10000000000) := imul_nn (4833414437/10000000000) (4943922831/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (18175321157/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18355620501/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4540605001/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4636029319/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp35 rp36 h1 h2
  have hx4 : (346539/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (349781/262144) := imul_nn (346539/262144) (349781/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (85/64) (1621/262144) (by norm_num) hx4
  have hc4 : (2342895009/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (153936861/625000000) := cos_encl2 _ (85/64) (isub (2342895009/10000000000) (153936861/625000000) (imul_nn (2402919421/10000000000) (600741341/2500000000) pt71.1 hd4.1 (by norm_num)) (imul_px (-15006103/2500000000) (15006103/2500000000) pt71.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (1211493833/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (121523179/125000000) := sin_encl2 _ (85/64) (iadd (1211493833/1250000000) (121523179/125000000) (imul_nn (9706809699/10000000000) (1941399057/2000000000) pt71.2 hd4.1 (by norm_num)) (imul_px (-2971807/2000000000) (2971807/2000000000) pt71.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (560890809/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (120510687/1000000000) := imul_nn (560890809/5000000000) (120510687/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (580065051/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (951353801/2000000000) := imul_nn (580065051/1250000000) (951353801/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (771884111/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19560727371/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1372173041/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (14028827643/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5 : (1609459/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1624333/1048576) := imul_nn (1609459/1048576) (1624333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1579/1024) (7437/1048576) (by norm_num) hx5
  have hc5 : (217098981/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (44862113/1250000000) := cos_encl2 _ (1579/1024) (isub (217098981/10000000000) (44862113/1250000000) (imul_nn (3599929/125000000) (57600313/2000000000) pt72.1 hd5.1 (by norm_num)) (imul_px (-70895339/10000000000) (70895339/10000000000) pt72.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9993557837/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (499894727/500000000) := sin_encl2 _ (1579/1024) (iadd (9993557837/10000000000) (499894727/500000000) (imul_nn (4997800241/5000000000) (1999170379/2000000000) pt72.2 hd5.1 (by norm_num)) (imul_px (-408529/2000000000) (408529/2000000000) pt72.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (23081807/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (78258851/5000000000) := imul_nn (23081807/2500000000) (78258851/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (2125015717/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (545019843/1250000000) := imul_nn (2125015717/5000000000) (545019843/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (19389430003/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19717245073/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4492940461/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (18388986387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp39 rp40 h1 h2
  have hx6 : (896021/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (904171/524288) := imul_nn (896021/524288) (904171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (879/512) (4075/524288) (by norm_num) hx6
  have hc6 : (-153172159/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1377882577/10000000000) := cos_encl2 _ (879/512) (isub (-153172159/1000000000) (-1377882577/10000000000) (imul_py (-181853007/1250000000) (-1454780111/10000000000) pt73.1 hd6.1 (by norm_num)) (imul_px (-38448767/5000000000) (38448767/5000000000) pt73.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9882002007/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9904915931/10000000000) := sin_encl2 _ (879/512) (iadd (9882002007/10000000000) (9904915931/10000000000) (imul_nn (2473327387/2500000000) (989360839/1000000000) pt73.2 hd6.1 (by norm_num)) (imul_nx (-11307541/10000000000) (11307541/10000000000) pt73.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-24322363/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-531886789/10000000000) := imul_px (-24322363/400000000) (-531886789/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (3814625723/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3932029199/10000000000) := imul_nn (3814625723/10000000000) (3932029199/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1173835683/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4796339571/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21786387567/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11160507793/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7 : (1946383/1048576) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1964273/1048576) := imul_nn (1946383/1048576) (1964273/1048576) hT hL7 (by norm_num)
  have hd7 := dtrig _ (3819/2048) (8945/1048576) (by norm_num) hx7
  have hc7 : (-23831963/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2815595697/10000000000) := cos_encl2 _ (3819/2048) (isub (-23831963/80000000) (-2815595697/10000000000) (imul_py (-362168531/1250000000) (-362155353/1250000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-81647127/10000000000) (81647127/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (2386501293/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (59973661/62500000) := sin_encl2 _ (3819/2048) (iadd (2386501293/2500000000) (59973661/62500000) (imul_nn (478536067/500000000) (1196383699/1250000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-3089521/1250000000) (3089521/1250000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-1092235649/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1001409593/10000000000) := imul_px (-1092235649/10000000000) (-1001409593/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3395182473/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (879563239/2500000000) := imul_nn (3395182473/10000000000) (879563239/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (17689135279/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (18183948691/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (629539251/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (12919634271/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2201962537/2500000000) (-4145891081/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (4804171409/2000000000) (6217573993/2500000000) hT hI7 (by norm_num)
  have e3 := icmul (-7645649543/10000000000) (-7009867151/10000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (3783678677/5000000000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (9568646659/10000000000) := iadd (3783678677/5000000000) (9568646659/10000000000) (iadd (15213006897/10000000000) (1657851381/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16873776699/10000000000) (2187756327/1250000000) hT hS7 (by norm_num)
  have f2 := imul_py (-12515895701/10000000000) (-2950965239/2500000000) hM hI7 (by norm_num)
  have f3 := icmul (23766277311/10000000000) (6156942673/2500000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (4049866963/10000000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (3125834503/5000000000) := isub (4049866963/10000000000) (3125834503/5000000000) (isub (5735527531/2000000000) (30017946317/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3783678677/5000000000)^2 ≤ PRe 7 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4049866963/10000000000)^2 ≤ PIm 7 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 7 σ t (33/64) (17/32) (77/80) (6151293/16777216) (3783678677/5000000000) (4049866963/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (297/320) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  rcases le_total t (121/128) with g1 | g1
  · 
    rcases le_total σ (33/64) with g2 | g2
    · 
      rcases le_total t (1199/1280) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        exact bx1 σ t h1 g2 g3 g1
    · 
      rcases le_total t (1199/1280) with g4 | g4
      · 
        exact bx2 σ t g2 h2 h3 g4
      · 
        exact bx3 σ t g2 h2 g4 g1
  · 
    rcases le_total σ (33/64) with g5 | g5
    · 
      rcases le_total t (1221/1280) with g6 | g6
      · 
        rcases le_total σ (65/128) with g7 | g7
        · 
          exact bx4 σ t h1 g7 g1 g6
        · 
          exact bx5 σ t g7 g5 g1 g6
      · 
        rcases le_total σ (65/128) with g8 | g8
        · 
          exact bx6 σ t h1 g8 g6 h4
        · 
          exact bx7 σ t g8 g5 g6 h4
    · 
      rcases le_total t (1221/1280) with g9 | g9
      · 
        exact bx8 σ t g5 h2 g1 g9
      · 
        exact bx9 σ t g5 h2 g9 h4

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re ≤ (17/32) → (297/320) ≤ |s.im| → |s.im| ≤ (77/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c18
end EM

#print axioms EM.RB_T110_c18.zeta_ne_zero_rect
