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

namespace RB_T110_c19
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

theorem pt0 : ((995547829/1250000000) ≤ Real.cos (665/1024) ∧ Real.cos (665/1024) ≤ (7964382633/10000000000)) ∧ ((1209439693/2000000000) ≤ Real.sin (665/1024) ∧ Real.sin (665/1024) ≤ (3023599233/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((257710753/500000000) ≤ Real.cos (527/512) ∧ Real.cos (527/512) ≤ (5154215061/10000000000)) ∧ ((8569367953/10000000000) ≤ Real.sin (527/512) ∧ Real.sin (527/512) ≤ (4284683977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((672745291/2500000000) ≤ Real.cos (2659/2048) ∧ Real.cos (2659/2048) ≤ (538196233/2000000000)) ∧ ((9631127679/10000000000) ≤ Real.sin (2659/2048) ∧ Real.sin (2659/2048) ≤ (15048637/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((314710963/5000000000) ≤ Real.cos (193/128) ∧ Real.cos (193/128) ≤ (629421927/10000000000)) ∧ ((9980171743/10000000000) ≤ Real.sin (193/128) ∧ Real.sin (193/128) ≤ (311880367/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-536099123/5000000000) ≤ Real.cos (3437/2048) ∧ Real.cos (3437/2048) ≤ (-214439649/2000000000)) ∧ ((9942353389/10000000000) ≤ Real.sin (3437/2048) ∧ Real.sin (3437/2048) ≤ (994235339/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp15 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp16 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp19 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp22 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt23 : ((7892971783/10000000000) ≤ Real.cos (677/1024) ∧ Real.cos (677/1024) ≤ (986621473/1250000000)) ∧ ((3070056857/5000000000) ≤ Real.sin (677/1024) ∧ Real.sin (677/1024) ≤ (1228022743/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((4994335027/10000000000) ≤ Real.cos (1073/1024) ∧ Real.cos (1073/1024) ≤ (1248583757/2500000000)) ∧ ((8663522241/10000000000) ≤ Real.sin (1073/1024) ∧ Real.sin (1073/1024) ≤ (4331761121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((1229900357/5000000000) ≤ Real.cos (677/512) ∧ Real.cos (677/512) ≤ (491960143/2000000000)) ∧ ((9692748859/10000000000) ≤ Real.sin (677/512) ∧ Real.sin (677/512) ≤ (484637443/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((356325321/10000000000) ≤ Real.cos (393/256) ∧ Real.cos (393/256) ≤ (178162661/5000000000)) ∧ ((2498412399/2500000000) ≤ Real.sin (393/256) ∧ Real.sin (393/256) ≤ (9993649597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-137748663/1000000000) ≤ Real.cos (875/512) ∧ Real.cos (875/512) ≤ (-1377486629/10000000000)) ∧ ((9904672159/10000000000) ≤ Real.sin (875/512) ∧ Real.sin (875/512) ≤ (61904201/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (297/320) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (674577/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (687343/1048576) := imul_nn (674577/1048576) (687343/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (665/1024) (6383/1048576) (by norm_num) hx2
  have hc2 : (7927423939/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2000298441/2500000000) := cos_encl2 _ (665/1024) (isub (7927423939/10000000000) (2000298441/2500000000) (imul_nn (796423507/1000000000) (7964382633/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-36811131/10000000000) (36811131/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1499651203/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3047840039/5000000000) := sin_encl2 _ (665/1024) (iadd (1499651203/2500000000) (3047840039/5000000000) (imul_nn (755885803/1250000000) (3023599233/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12120403/2500000000) (12120403/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (217053201/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1384116687/2500000000) := imul_nn (217053201/400000000) (1384116687/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4106051303/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (843587371/2000000000) := imul_nn (4106051303/10000000000) (843587371/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (617053201/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3884116687/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4106051303/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (843587371/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272353/262144) := imul_nn (267295/262144) (272353/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (527/512) (2529/262144) (by norm_num) hx3
  have hc3 : (1014260669/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (130922173/250000000) := cos_encl2 _ (527/512) (isub (1014260669/2000000000) (130922173/250000000) (imul_nn (1288493801/2500000000) (5154215061/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82671859/10000000000) (82671859/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519244553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8619092571/10000000000) := sin_encl2 _ (527/512) (iadd (8519244553/10000000000) (8619092571/10000000000) (imul_nn (856896917/1000000000) (4284683977/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-49724617/10000000000) (49724617/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2780953959/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2921478231/10000000000) := imul_nn (2780953959/10000000000) (2921478231/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (583962969/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4808293877/10000000000) := imul_nn (583962969/1250000000) (4808293877/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1137955249/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18457944979/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1755551011/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2256557683/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (337169/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (343535/262144) := imul_nn (337169/262144) (343535/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2659/2048) (3183/262144) (by norm_num) hx4
  have hc4 : (1286919947/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (561584813/2000000000) := cos_encl2 _ (2659/2048) (isub (1286919947/5000000000) (561584813/2000000000) (imul_nn (1345391397/5000000000) (538196233/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1169429/100000000) (1169429/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4798871663/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4831901031/5000000000) := sin_encl2 _ (2659/2048) (iadd (4798871663/5000000000) (4831901031/5000000000) (imul_nn (2407604427/2500000000) (15048637/15625000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16337191/5000000000) (16337191/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (48238057/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (67221953/500000000) := imul_nn (48238057/400000000) (67221953/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4496943371/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (72297589/156250000) := imul_nn (4496943371/10000000000) (72297589/156250000) hp4 hs4 (by norm_num)
  have hS4 : (19413235409/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19802384039/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6637349213/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3413319107/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (97895/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (99737/65536) := imul_nn (97895/65536) (99737/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (193/128) (921/65536) (by norm_num) hx5
  have hc5 : (489104977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (769676721/10000000000) := cos_encl2 _ (193/128) (isub (489104977/10000000000) (769676721/10000000000) (imul_nn (629359771/10000000000) (629421927/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70127397/5000000000) (70127397/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4985170367/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2497254307/2500000000) := sin_encl2 _ (193/128) (iadd (4985170367/5000000000) (2497254307/2500000000) (imul_nn (4989593109/5000000000) (311880367/312500000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2211371/2500000000) (2211371/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (101419787/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (81831531/2500000000) := imul_nn (101419787/5000000000) (81831531/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (2067429049/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (849620679/2000000000) := imul_nn (2067429049/5000000000) (849620679/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (19616074983/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (20129710163/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4352389131/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17901379823/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (871719/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (888025/524288) := imul_nn (871719/524288) (888025/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3437/2048) (8153/524288) (by norm_num) hx6
  have hc6 : (-61340397/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-91745891/1000000000) := cos_encl2 _ (3437/2048) (isub (-61340397/500000000) (-91745891/1000000000) (imul_py (-536099123/5000000000) (-268017151/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-77304847/5000000000) (77304847/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (992447791/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9959026731/10000000000) := sin_encl2 _ (3437/2048) (iadd (992447791/1000000000) (9959026731/10000000000) (imul_nn (9941151251/10000000000) (994235339/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-16673341/10000000000) (16673341/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-236784851/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-17218883/500000000) := imul_px (-236784851/5000000000) (-17218883/500000000) hp6 hc6 (by norm_num)
  have hi6 : (745051021/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3844361583/10000000000) := imul_nn (745051021/2000000000) (3844361583/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (19142505281/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19785332503/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21134811629/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10872870703/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-9274374611/10000000000) (-1734789541/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (19615747043/10000000000) (20556521173/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-710354553/2500000000) (-51656649/250000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (374997711/500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2454076877/2500000000) := iadd (374997711/500000000) (2454076877/2500000000) (iadd (646335777/625000000) (2970643367/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17766637713/10000000000) (4675830533/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2038663257/2000000000) (-9576711519/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (2235153063/1000000000) (11533084749/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (2138589867/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6545107787/10000000000) := isub (2138589867/5000000000) (6545107787/10000000000) (isub (1708959327/625000000) (28896638417/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (374997711/500000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (2138589867/5000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (121/128) (404769/1048576) (374997711/500000000) (2138589867/5000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (297/320) ≤ t) (h4 : t ≤ (121/128)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (297/320) ≤ t ∧ t ≤ (121/128) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (674577/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (687343/1048576) := imul_nn (674577/1048576) (687343/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (665/1024) (6383/1048576) (by norm_num) hx2
  have hc2 : (7927423939/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2000298441/2500000000) := cos_encl2 _ (665/1024) (isub (7927423939/10000000000) (2000298441/2500000000) (imul_nn (796423507/1000000000) (7964382633/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-36811131/10000000000) (36811131/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1499651203/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3047840039/5000000000) := sin_encl2 _ (665/1024) (iadd (1499651203/2500000000) (3047840039/5000000000) (imul_nn (755885803/1250000000) (3023599233/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-12120403/2500000000) (12120403/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5367877543/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5476827933/10000000000) := imul_nn (5367877543/10000000000) (5476827933/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4061820877/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4172501243/10000000000) := imul_nn (4061820877/10000000000) (4172501243/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15367877543/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15476827933/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4061820877/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4172501243/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (267295/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (272353/262144) := imul_nn (267295/262144) (272353/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (527/512) (2529/262144) (by norm_num) hx3
  have hc3 : (1014260669/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (130922173/250000000) := cos_encl2 _ (527/512) (isub (1014260669/2000000000) (130922173/250000000) (imul_nn (1288493801/2500000000) (5154215061/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82671859/10000000000) (82671859/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (8519244553/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8619092571/10000000000) := sin_encl2 _ (527/512) (iadd (8519244553/10000000000) (8619092571/10000000000) (imul_nn (856896917/1000000000) (4284683977/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-49724617/10000000000) (49724617/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (170851501/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1435878347/5000000000) := imul_nn (170851501/625000000) (1435878347/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (918438907/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (945292009/2000000000) := imul_nn (918438907/2000000000) (945292009/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (18101501559/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18348584627/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2163503853/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1112370161/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (337169/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (343535/262144) := imul_nn (337169/262144) (343535/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2659/2048) (3183/262144) (by norm_num) hx4
  have hc4 : (1286919947/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (561584813/2000000000) := cos_encl2 _ (2659/2048) (isub (1286919947/5000000000) (561584813/2000000000) (imul_nn (1345391397/5000000000) (538196233/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1169429/100000000) (1169429/100000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (4798871663/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4831901031/5000000000) := sin_encl2 _ (2659/2048) (iadd (4798871663/5000000000) (4831901031/5000000000) (imul_nn (2407604427/2500000000) (15048637/15625000) pt6.2 hd4.1 (by norm_num)) (imul_px (-16337191/5000000000) (16337191/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (590055209/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (328907617/2500000000) := imul_nn (590055209/5000000000) (328907617/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (2200291657/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4527897527/10000000000) := imul_nn (2200291657/5000000000) (4527897527/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19281611977/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3932843019/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6527299363/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2685371763/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (97895/65536) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (99737/65536) := imul_nn (97895/65536) (99737/65536) hT hL5 (by norm_num)
  have hd5 := dtrig _ (193/128) (921/65536) (by norm_num) hx5
  have hc5 : (489104977/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (769676721/10000000000) := cos_encl2 _ (193/128) (isub (489104977/10000000000) (769676721/10000000000) (imul_nn (629359771/10000000000) (629421927/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-70127397/5000000000) (70127397/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4985170367/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2497254307/2500000000) := sin_encl2 _ (193/128) (iadd (4985170367/5000000000) (2497254307/2500000000) (imul_nn (4989593109/5000000000) (311880367/312500000) pt9.2 hd5.1 (by norm_num)) (imul_px (-2211371/2500000000) (2211371/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (197802269/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (319197347/10000000000) := imul_nn (197802269/10000000000) (319197347/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (403217329/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4142606513/10000000000) := imul_nn (403217329/1000000000) (4142606513/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9739707123/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9991706221/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1067923251/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1098091583/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-9054983763/10000000000) (-2130560933/2500000000) hM hS5 (by norm_num)
  have e2 := imul_nn (15858660277/10000000000) (16608635193/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (197802269/2000000000) (319197347/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7792687859/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2420594549/2500000000) := iadd (7792687859/10000000000) (2420594549/2500000000) (iadd (3401838257/5000000000) (8086391461/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18079331347/10000000000) (755622783/400000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7961163977/10000000000) (-7475462757/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (403217329/200000000) (4142606513/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4841761539/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3345433551/5000000000) := isub (4841761539/10000000000) (3345433551/5000000000) (isub (3194349263/1250000000) (1678233347/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7792687859/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4841761539/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (121/128) (3478891/8388608) (7792687859/10000000000) (4841761539/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (121/128) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (77/80) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (343467/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/524288) := imul_nn (343467/524288) (349781/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (677/1024) (3157/524288) (by norm_num) hx2
  have hc2 : (1963963999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7929944477/10000000000) := cos_encl2 _ (677/1024) (isub (1963963999/2500000000) (7929944477/10000000000) (imul_nn (7892828689/10000000000) (986621473/1250000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-36972693/10000000000) (36972693/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6092474871/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3093820621/5000000000) := sin_encl2 _ (677/1024) (iadd (6092474871/10000000000) (3093820621/5000000000) (imul_nn (3070001199/5000000000) (1228022743/2000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-47527527/10000000000) (47527527/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1344335423/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5487165441/10000000000) := imul_nn (1344335423/2500000000) (5487165441/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4170305457/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (85631397/200000000) := imul_nn (4170305457/10000000000) (85631397/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3844335423/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15487165441/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4170305457/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (85631397/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (272181/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (277195/262144) := imul_nn (272181/262144) (277195/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1073/1024) (2507/262144) (by norm_num) hx3
  have hc3 : (4911253509/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1269297039/2500000000) := cos_encl2 _ (1073/1024) (isub (4911253509/10000000000) (1269297039/2500000000) (imul_nn (4994106637/10000000000) (1248583757/2500000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-10356641/1250000000) (10356641/1250000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4307681503/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (544455331/625000000) := sin_encl2 _ (1073/1024) (iadd (4307681503/5000000000) (544455331/625000000) (imul_nn (433156303/500000000) (4331761121/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-23881527/5000000000) (23881527/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (673296831/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2832387809/10000000000) := imul_nn (673296831/2500000000) (2832387809/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1181103073/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1214931253/2500000000) := imul_nn (1181103073/2500000000) (1214931253/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2258816127/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (73278213/40000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8894717749/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4570647431/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (343467/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (349781/262144) := imul_nn (343467/262144) (349781/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (677/512) (3157/262144) (by norm_num) hx4
  have hc4 : (292861571/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2576530483/10000000000) := cos_encl2 _ (677/512) (isub (292861571/1250000000) (2576530483/10000000000) (imul_nn (38431599/156250000) (491960143/2000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-14591221/1250000000) (14591221/1250000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9662422591/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9722372239/10000000000) := sin_encl2 _ (677/512) (iadd (9662422591/10000000000) (9722372239/10000000000) (imul_nn (969204597/1000000000) (484637443/500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-29623379/10000000000) (29623379/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1097742963/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6168237/50000000) := imul_nn (1097742963/10000000000) (6168237/50000000) hp4 hc4 (by norm_num)
  have hi4 : (2263624153/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4655089201/10000000000) := imul_nn (2263624153/5000000000) (4655089201/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (19168271979/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (391064013/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2684393211/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13796384063/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (1595123/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1624333/1048576) := imul_nn (1595123/1048576) (1624333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (393/256) (14605/1048576) (by norm_num) hx5
  have hc5 : (108547537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (99104201/2000000000) := cos_encl2 _ (393/256) (isub (108547537/5000000000) (99104201/2000000000) (imul_nn (356290757/10000000000) (178162661/5000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-139195683/10000000000) (139195683/10000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9987717161/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2499653161/2500000000) := sin_encl2 _ (393/256) (iadd (9987717161/10000000000) (2499653161/2500000000) (imul_nn (624542513/625000000) (9993649597/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-4963047/10000000000) (4963047/10000000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (90032763/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (210733891/10000000000) := imul_nn (90032763/10000000000) (210733891/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4142064377/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4252184109/10000000000) := imul_nn (4142064377/10000000000) (4252184109/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9629152371/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19763934541/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (548875951/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4512142043/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (887829/524288) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (904171/524288) := imul_nn (887829/524288) (904171/524288) hT hL6 (by norm_num)
  have hd6 := dtrig _ (875/512) (8171/524288) (by norm_num) hx6
  have hc6 : (-191481301/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1222955561/10000000000) := cos_encl2 _ (875/512) (isub (-191481301/1250000000) (-1222955561/10000000000) (imul_py (-137748663/1000000000) (-1377319339/10000000000) pt27.1 hd6.1 (by norm_num)) (imul_px (-77181889/5000000000) (77181889/5000000000) pt27.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (2470500307/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (1985228043/2000000000) := sin_encl2 _ (875/512) (iadd (2470500307/2500000000) (1985228043/2000000000) (imul_nn (9903469283/10000000000) (61904201/62500000) pt27.2 hd6.1 (by norm_num)) (imul_nx (-4293611/2000000000) (4293611/2000000000) pt27.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-147830381/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-229524489/5000000000) := imul_px (-147830381/2500000000) (-229524489/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (741862209/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (3831666803/10000000000) := imul_nn (741862209/2000000000) (3831666803/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (9333491609/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (19304885563/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21273341477/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (875209399/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2262291277/2500000000) (-845847677/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (10054977807/5000000000) (5264931541/2500000000) hT hI6 (by norm_num)
  have e3 := icmul (-443491143/1250000000) (-688573467/2500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (3756430681/5000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4923477763/5000000000) := iadd (3756430681/5000000000) (4923477763/5000000000) (iadd (5530395253/5000000000) (6300624697/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17646132573/10000000000) (3716190471/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2051272029/2000000000) (-1204935357/1250000000) hM hI6 (by norm_num)
  have f3 := icmul (2225586627/1000000000) (11495000409/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4295614611/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (658144623/1000000000) := isub (4295614611/10000000000) (658144623/1000000000) (isub (27285615429/10000000000) (461397/160000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (3756430681/5000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4295614611/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (17/32) (35/64) (77/80) (404769/1048576) (3756430681/5000000000) (4295614611/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (121/128) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (121/128) ≤ t ∧ t ≤ (77/80) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp15 rp16 h1 h2
  have hx2 : (343467/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (349781/524288) := imul_nn (343467/524288) (349781/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (677/1024) (3157/524288) (by norm_num) hx2
  have hc2 : (1963963999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7929944477/10000000000) := cos_encl2 _ (677/1024) (isub (1963963999/2500000000) (7929944477/10000000000) (imul_nn (7892828689/10000000000) (986621473/1250000000) pt23.1 hd2.1 (by norm_num)) (imul_px (-36972693/10000000000) (36972693/10000000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6092474871/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3093820621/5000000000) := sin_encl2 _ (677/1024) (iadd (6092474871/10000000000) (3093820621/5000000000) (imul_nn (3070001199/5000000000) (1228022743/2000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-47527527/10000000000) (47527527/10000000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2659708457/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (54280577/100000000) := imul_nn (2659708457/5000000000) (54280577/100000000) hp2 hc2 (by norm_num)
  have hi2 : (825076577/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (264715549/625000000) := imul_nn (825076577/2000000000) (264715549/625000000) hp2 hs2 (by norm_num)
  have hS2 : (7659708457/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (154280577/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (825076577/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (264715549/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp17 rp18 h1 h2
  have hx3 : (272181/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (277195/262144) := imul_nn (272181/262144) (277195/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1073/1024) (2507/262144) (by norm_num) hx3
  have hc3 : (4911253509/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1269297039/2500000000) := cos_encl2 _ (1073/1024) (isub (4911253509/10000000000) (1269297039/2500000000) (imul_nn (4994106637/10000000000) (1248583757/2500000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-10356641/1250000000) (10356641/1250000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4307681503/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (544455331/625000000) := sin_encl2 _ (1073/1024) (iadd (4307681503/5000000000) (544455331/625000000) (imul_nn (433156303/500000000) (4331761121/5000000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-23881527/5000000000) (23881527/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (264735111/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (278418253/1000000000) := imul_nn (264735111/1000000000) (278418253/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (4644006011/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2388507929/5000000000) := imul_nn (4644006011/10000000000) (2388507929/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (2245846003/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1821224023/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (274043403/312500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4506232321/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4 : (343467/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (349781/262144) := imul_nn (343467/262144) (349781/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (677/512) (3157/262144) (by norm_num) hx4
  have hc4 : (292861571/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2576530483/10000000000) := cos_encl2 _ (677/512) (isub (292861571/1250000000) (2576530483/10000000000) (imul_nn (38431599/156250000) (491960143/2000000000) pt25.1 hd4.1 (by norm_num)) (imul_px (-14591221/1250000000) (14591221/1250000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9662422591/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9722372239/10000000000) := sin_encl2 _ (677/512) (iadd (9662422591/10000000000) (9722372239/10000000000) (imul_nn (969204597/1000000000) (484637443/500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-29623379/10000000000) (29623379/10000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (268555159/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (75450803/625000000) := imul_nn (268555159/2500000000) (75450803/625000000) hp4 hc4 (by norm_num)
  have hi4 : (2215119439/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4555340117/10000000000) := imul_nn (2215119439/5000000000) (4555340117/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (952049433/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9709726539/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6599813887/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13567804759/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp21 rp22 h1 h2
  have hx5 : (1595123/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1624333/1048576) := imul_nn (1595123/1048576) (1624333/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (393/256) (14605/1048576) (by norm_num) hx5
  have hc5 : (108547537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (99104201/2000000000) := cos_encl2 _ (393/256) (isub (108547537/5000000000) (99104201/2000000000) (imul_nn (356290757/10000000000) (178162661/5000000000) pt26.1 hd5.1 (by norm_num)) (imul_px (-139195683/10000000000) (139195683/10000000000) pt26.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9987717161/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2499653161/2500000000) := sin_encl2 _ (393/256) (iadd (9987717161/10000000000) (2499653161/2500000000) (imul_nn (624542513/625000000) (9993649597/10000000000) pt26.2 hd5.1 (by norm_num)) (imul_px (-4963047/10000000000) (4963047/10000000000) pt26.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (17559379/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (205500551/10000000000) := imul_nn (17559379/2000000000) (205500551/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (4039200609/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4146585887/10000000000) := imul_nn (4039200609/10000000000) (4146585887/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (3825757111/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (19624953629/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17238828383/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8857195323/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-4446278557/5000000000) (-52305273/62500000) hM hS5 (by norm_num)
  have e2 := imul_nn (3259215991/2000000000) (17050100997/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (17559379/400000000) (205500551/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1960626829/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (1213595009/1250000000) := iadd (1960626829/2500000000) (1213595009/1250000000) (iadd (7403522841/10000000000) (8681257317/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9041340047/5000000000) (4722254467/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-4013416631/5000000000) (-7541987417/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (4039200609/2000000000) (4146585887/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (1222934519/2500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (1343969617/2000000000) := isub (1222934519/2500000000) (1343969617/2000000000) (isub (25624667511/10000000000) (2691585113/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1960626829/2500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1222934519/2500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (35/64) (9/16) (77/80) (3478891/8388608) (1960626829/2500000000) (1222934519/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (297/320) ≤ t) (h4 : t ≤ (77/80)) : ZC σ t := by
  rcases le_total t (121/128) with g1 | g1
  · 
    rcases le_total σ (35/64) with g2 | g2
    · 
      exact bx0 σ t h1 g2 h3 g1
    · 
      exact bx1 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (35/64) with g3 | g3
    · 
      exact bx2 σ t h1 g3 g1 h4
    · 
      exact bx3 σ t g3 h2 g1 h4

theorem zeta_ne_zero_rect (s : ℂ) : (17/32) ≤ s.re → s.re ≤ (9/16) → (297/320) ≤ |s.im| → |s.im| ≤ (77/80) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c19
end EM

#print axioms EM.RB_T110_c19.zeta_ne_zero_rect
