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

namespace RB_T110_c28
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

theorem pt0 : ((7817433019/10000000000) ≤ Real.cos (1379/2048) ∧ Real.cos (1379/2048) ≤ (390871651/500000000)) ∧ ((3118001803/5000000000) ≤ Real.sin (1379/2048) ∧ Real.sin (1379/2048) ≤ (6236003607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((2414230141/5000000000) ≤ Real.cos (2185/2048) ∧ Real.cos (2185/2048) ≤ (4828460283/10000000000)) ∧ ((437852633/500000000) ≤ Real.sin (2185/2048) ∧ Real.sin (2185/2048) ≤ (8757052661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((556803059/2500000000) ≤ Real.cos (2757/2048) ∧ Real.cos (2757/2048) ≤ (2227212237/10000000000)) ∧ ((9748821757/10000000000) ≤ Real.sin (2757/2048) ∧ Real.sin (2757/2048) ≤ (4874410879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((39039831/5000000000) ≤ Real.cos (3201/2048) ∧ Real.cos (3201/2048) ≤ (78079663/10000000000)) ∧ ((9999695173/10000000000) ≤ Real.sin (3201/2048) ∧ Real.sin (3201/2048) ≤ (4999847587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-1681471623/10000000000) ≤ Real.cos (3563/2048) ∧ Real.cos (3563/2048) ≤ (-840735811/5000000000)) ∧ ((4928809521/5000000000) ≤ Real.sin (3563/2048) ∧ Real.sin (3563/2048) ≤ (9857619043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((30975279/40000000) ≤ Real.cos (1403/2048) ∧ Real.cos (1403/2048) ≤ (7743819751/10000000000)) ∧ ((1265436773/2000000000) ≤ Real.sin (1403/2048) ∧ Real.sin (1403/2048) ≤ (3163591933/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((72825541/156250000) ≤ Real.cos (139/128) ∧ Real.cos (139/128) ≤ (37286677/80000000)) ∧ ((2211851891/2500000000) ≤ Real.sin (139/128) ∧ Real.sin (139/128) ≤ (1769481513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((996674433/5000000000) ≤ Real.cos (1403/1024) ∧ Real.cos (1403/1024) ≤ (1993348867/10000000000)) ∧ ((2449828569/2500000000) ≤ Real.sin (1403/1024) ∧ Real.sin (1403/1024) ≤ (9799314277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-50056619/2500000000) ≤ Real.cos (1629/1024) ∧ Real.cos (1629/1024) ≤ (-8009059/400000000)) ∧ ((4998997633/5000000000) ≤ Real.sin (1629/1024) ∧ Real.sin (1629/1024) ≤ (9997995267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp28 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp31 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((155615199/200000000) ≤ Real.cos (1391/2048) ∧ Real.cos (1391/2048) ≤ (7780759951/10000000000)) ∧ ((98151587/156250000) ≤ Real.sin (1391/2048) ∧ Real.sin (1391/2048) ≤ (6281701569/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2112817917/10000000000) ≤ Real.cos (2781/2048) ∧ Real.cos (2781/2048) ≤ (1056408959/5000000000)) ∧ ((1221781489/1250000000) ≤ Real.sin (2781/2048) ∧ Real.sin (2781/2048) ≤ (9774251913/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-58637959/10000000000) ≤ Real.cos (3229/2048) ∧ Real.cos (3229/2048) ≤ (-29318979/5000000000)) ∧ ((4999914039/5000000000) ≤ Real.sin (3229/2048) ∧ Real.sin (3229/2048) ≤ (9999828079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((1123970219/2500000000) ≤ Real.cos (1131/1024) ∧ Real.cos (1131/1024) ≤ (4495880877/10000000000)) ∧ ((4466179999/5000000000) ≤ Real.sin (1131/1024) ∧ Real.sin (1131/1024) ≤ (8932359999/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((219793059/1250000000) ≤ Real.cos (2855/2048) ∧ Real.cos (2855/2048) ≤ (1758344473/10000000000)) ∧ ((1968839503/2000000000) ≤ Real.sin (2855/2048) ∧ Real.sin (2855/2048) ≤ (2461049379/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-236750123/5000000000) ≤ Real.cos (1657/1024) ∧ Real.cos (1657/1024) ≤ (-94700049/2000000000)) ∧ ((1997756717/2000000000) ≤ Real.sin (1657/1024) ∧ Real.sin (1657/1024) ≤ (4994391793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((3795117517/5000000000) ≤ Real.cos (363/512) ∧ Real.cos (363/512) ≤ (1518047007/2000000000)) ∧ ((1627658059/2500000000) ≤ Real.sin (363/512) ∧ Real.sin (363/512) ≤ (6510632237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((4324977347/10000000000) ≤ Real.cos (2301/2048) ∧ Real.cos (2301/2048) ≤ (1081244337/2500000000)) ∧ ((45081751/50000000) ≤ Real.sin (2301/2048) ∧ Real.sin (2301/2048) ≤ (9016350201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-2587454569/10000000000) ≤ Real.cos (3753/2048) ∧ Real.cos (3753/2048) ≤ (-323431821/1250000000)) ∧ ((9659455411/10000000000) ≤ Real.sin (3753/2048) ∧ Real.sin (3753/2048) ≤ (2414863853/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (77/80) ≤ t) (h4 : t ≤ (627/640)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/80) ≤ t ∧ t ≤ (627/640) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (699561/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (712535/1048576) := imul_nn (699561/1048576) (712535/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1379/2048) (6487/1048576) (by norm_num) hx2
  have hc2 : (7778704477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1571202393/2000000000) := cos_encl2 _ (1379/2048) (isub (7778704477/10000000000) (1571202393/2000000000) (imul_nn (3908641711/5000000000) (390871651/500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-7715789/2000000000) (7715789/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1546880459/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3142183021/5000000000) := sin_encl2 _ (1379/2048) (iadd (1546880459/2500000000) (3142183021/5000000000) (imul_nn (6235884271/10000000000) (6236003607/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-9672487/2000000000) (9672487/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5154310849/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5319524867/10000000000) := imul_nn (5154310849/10000000000) (5319524867/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (819992867/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4255319567/10000000000) := imul_nn (819992867/2000000000) (4255319567/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15154310849/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15319524867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (819992867/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4255319567/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (1108779/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1128661/1048576) := imul_nn (1108779/1048576) (1128661/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2185/2048) (9941/1048576) (by norm_num) hx3
  have hc3 : (4745222261/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2455740657/5000000000) := cos_encl2 _ (2185/2048) (isub (4745222261/10000000000) (2455740657/5000000000) (imul_nn (1207060823/2500000000) (4828460283/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-83021031/10000000000) (83021031/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1088860377/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1760565753/2000000000) := sin_encl2 _ (2185/2048) (iadd (1088860377/1250000000) (1760565753/2000000000) (imul_nn (109458239/125000000) (8757052661/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-5722013/1250000000) (5722013/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1235764473/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (264747537/1000000000) := imul_nn (1235764473/5000000000) (264747537/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (4537026579/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4745059759/10000000000) := imul_nn (4537026579/10000000000) (4745059759/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3525167959/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17967000237/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4318495457/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4500189663/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (1399059/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1424109/1048576) := imul_nn (1399059/1048576) (1424109/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2757/2048) (12525/1048576) (by norm_num) hx4
  have hc4 : (2110605907/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2343659679/10000000000) := cos_encl2 _ (2757/2048) (isub (2110605907/10000000000) (2343659679/10000000000) (imul_nn (2227053349/10000000000) (2227212237/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-58223721/5000000000) (58223721/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9721522747/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4887712649/5000000000) := sin_encl2 _ (2757/2048) (iadd (9721522747/10000000000) (4887712649/5000000000) (imul_nn (9748126287/10000000000) (4874410879/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-1330177/500000000) (1330177/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (28959023/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1074573057/10000000000) := imul_nn (28959023/312500000) (1074573057/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (853671981/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2241026873/5000000000) := imul_nn (853671981/2000000000) (2241026873/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18552528531/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9520786647/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12905350819/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (842652067/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (406083/262144) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (413373/262144) := imul_nn (406083/262144) (413373/262144) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3201/2048) (3645/262144) (by norm_num) hx5
  have hc5 : (-60969363/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (10856057/500000000) := cos_encl2 _ (3201/2048) (isub (-60969363/10000000000) (10856057/500000000) (imul_nn (39036057/5000000000) (78079663/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-139041477/10000000000) (139041477/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9997642851/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10000780839/10000000000) := sin_encl2 _ (3201/2048) (iadd (9997642851/10000000000) (10000780839/10000000000) (imul_nn (2499682129/2500000000) (4999847587/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-217133/2000000000) (217133/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-24657053/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (43903751/5000000000) := imul_px (-24657053/10000000000) (43903751/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3844890669/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4044486761/10000000000) := imul_nn (3844890669/10000000000) (4044486761/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (9263935739/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4782345199/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1046890093/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17526919833/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (1807879/1048576) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1840633/1048576) := imul_nn (1807879/1048576) (1840633/1048576) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3563/2048) (16377/1048576) (by norm_num) hx6
  have hc6 : (-917715557/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-190913381/1250000000) := cos_encl2 _ (3563/2048) (isub (-917715557/5000000000) (-190913381/1250000000) (imul_py (-1681471623/10000000000) (-1681266539/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-153959491/10000000000) (153959491/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (9830154977/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (9883880813/10000000000) := sin_encl2 _ (3563/2048) (iadd (9830154977/10000000000) (9883880813/10000000000) (imul_nn (9856416747/10000000000) (9857619043/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_nx (-2626177/1000000000) (2626177/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-167482027/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-527107141/10000000000) := imul_px (-167482027/2500000000) (-527107141/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (84815049/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (225474601/625000000) := imul_nn (84815049/250000000) (225474601/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1785794337/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3720454731/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2517855431/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (21134513449/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-325539789/400000000) (-3627394747/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (9693743409/5000000000) (4141043729/2000000000) hT hI6 (by norm_num)
  have e3 := icmul (-502446081/1250000000) (-1581321423/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1445884689/2000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (2057557261/2000000000) := iadd (1445884689/2000000000) (2057557261/2000000000) (iadd (11248992093/10000000000) (13450429151/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17188270493/10000000000) (4556103743/2500000000) hT hS6 (by norm_num)
  have f2 := imul_py (-4623174817/5000000000) (-163660603/200000000) hM hI6 (by norm_num)
  have f3 := icmul (254445147/125000000) (676423803/312500000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (3725738947/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3557576423/5000000000) := isub (3725738947/10000000000) (3557576423/5000000000) (isub (25371300643/10000000000) (13735382303/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1445884689/2000000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (3725738947/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (19/32) (627/640) (6123645/16777216) (1445884689/2000000000) (3725738947/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (627/640) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (362309/524288) := imul_nn (356027/524288) (362309/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (3141/524288) (by norm_num) hx2
  have hc2 : (7705774733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7781725797/10000000000) := cos_encl2 _ (1403/2048) (isub (7705774733/10000000000) (7781725797/10000000000) (imul_nn (7743680779/10000000000) (7743819751/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-18953023/5000000000) (18953023/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6280677231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (796697119/1250000000) := sin_encl2 _ (1403/2048) (iadd (6280677231/10000000000) (796697119/1250000000) (imul_nn (6327070317/10000000000) (3163591933/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-23196543/5000000000) (23196543/5000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2580793417/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (526922363/1000000000) := imul_nn (2580793417/5000000000) (526922363/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4207008643/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4315726763/10000000000) := imul_nn (4207008643/10000000000) (4315726763/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7580793417/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1526922363/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4207008643/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4315726763/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (574399/524288) := imul_nn (564289/524288) (574399/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (5055/524288) (by norm_num) hx3
  have hc3 : (4575314401/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4746138209/10000000000) := cos_encl2 _ (139/128) (isub (4575314401/10000000000) (4746138209/10000000000) (imul_nn (932123597/2000000000) (37286677/80000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-2665737/312500000) (2665737/312500000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4401029103/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8892345689/10000000000) := sin_encl2 _ (139/128) (iadd (4401029103/5000000000) (8892345689/10000000000) (imul_nn (884699633/1000000000) (1769481513/2000000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-11234531/2500000000) (11234531/2500000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2424292813/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2558349143/10000000000) := imul_nn (2424292813/10000000000) (2558349143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4663890737/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1198328197/2500000000) := imul_nn (4663890737/10000000000) (1198328197/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (17585879647/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17827572773/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (443544969/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9109039551/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (362309/262144) := imul_nn (356027/262144) (362309/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (3141/262144) (by norm_num) hx4
  have hc4 : (1875790743/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110763899/10000000000) := cos_encl2 _ (1403/1024) (isub (1875790743/10000000000) (2110763899/10000000000) (imul_nn (79728231/400000000) (1993348867/10000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-14676879/1250000000) (14676879/1250000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774726609/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613949907/625000000) := sin_encl2 _ (1403/1024) (iadd (9774726609/10000000000) (613949907/625000000) (imul_nn (2449652711/2500000000) (9799314277/10000000000) pt21.2 hd4.1 (by norm_num)) (imul_px (-4776847/2000000000) (4776847/2000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (841624393/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (241947459/2500000000) := imul_nn (841624393/10000000000) (241947459/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (4385696209/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1125989467/2500000000) := imul_nn (4385696209/10000000000) (1125989467/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (460687601/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18795362609/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13256595589/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13612997419/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (826669/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (841427/524288) := imul_nn (826669/524288) (841427/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1629/1024) (7379/524288) (by norm_num) hx5
  have hc5 : (-340941517/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-29745801/5000000000) := cos_encl2 _ (1629/1024) (isub (-340941517/10000000000) (-29745801/5000000000) (imul_py (-50056619/2500000000) (-200206643/10000000000) pt24.1 hd5.1 (by norm_num)) (imul_px (-140715041/10000000000) (140715041/10000000000) pt24.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (4997093489/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (250020333/250000000) := sin_encl2 _ (1629/1024) (iadd (4997093489/5000000000) (250020333/250000000) (imul_nn (9997005031/10000000000) (9997995267/10000000000) pt24.2 hd5.1 (by norm_num)) (imul_nx (-2818053/10000000000) (2818053/10000000000) pt24.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-137882579/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-5865479/2500000000) := imul_px (-137882579/10000000000) (-5865479/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (1970721727/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4044499897/10000000000) := imul_nn (1970721727/5000000000) (4044499897/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (18289621461/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18771900693/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17198039043/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4414374329/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-4106353277/5000000000) (-7715934053/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (8424351937/5000000000) (17602317637/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-137882579/2000000000) (-5865479/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (317863377/400000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (2442268501/2500000000) := iadd (317863377/400000000) (2442268501/2500000000) (iadd (215899933/250000000) (308949487/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (716724541/400000000) (2339154813/1250000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1931288769/2500000000) (-7255422721/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (1970721727/1000000000) (4044499897/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4951036761/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (673117631/1000000000) := isub (4951036761/10000000000) (673117631/1000000000) (isub (12586768123/5000000000) (1321919679/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (317863377/400000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4951036761/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (9/16) (37/64) (319/320) (6784993/16777216) (317863377/400000000) (4951036761/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (627/640) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨4, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (627/640) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (356027/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (362309/524288) := imul_nn (356027/524288) (362309/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1403/2048) (3141/524288) (by norm_num) hx2
  have hc2 : (7705774733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7781725797/10000000000) := cos_encl2 _ (1403/2048) (isub (7705774733/10000000000) (7781725797/10000000000) (imul_nn (7743680779/10000000000) (7743819751/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_px (-18953023/5000000000) (18953023/5000000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6280677231/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (796697119/1250000000) := sin_encl2 _ (1403/2048) (iadd (6280677231/10000000000) (796697119/1250000000) (imul_nn (6327070317/10000000000) (3163591933/5000000000) pt15.2 hd2.1 (by norm_num)) (imul_px (-23196543/5000000000) (23196543/5000000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1276496569/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5212463729/10000000000) := imul_nn (1276496569/2500000000) (5212463729/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4161690791/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2134618949/5000000000) := imul_nn (4161690791/10000000000) (2134618949/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3776496569/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15212463729/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4161690791/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2134618949/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (564289/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (574399/524288) := imul_nn (564289/524288) (574399/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (139/128) (5055/524288) (by norm_num) hx3
  have hc3 : (4575314401/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4746138209/10000000000) := cos_encl2 _ (139/128) (isub (4575314401/10000000000) (4746138209/10000000000) (imul_nn (932123597/2000000000) (37286677/80000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-2665737/312500000) (2665737/312500000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4401029103/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8892345689/10000000000) := sin_encl2 _ (139/128) (iadd (4401029103/5000000000) (8892345689/10000000000) (imul_nn (884699633/1000000000) (1769481513/2000000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-11234531/2500000000) (11234531/2500000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (595758289/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (628701889/2500000000) := imul_nn (595758289/2500000000) (628701889/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (4584514791/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1177933361/2500000000) := imul_nn (4584514791/10000000000) (1177933361/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (2186127429/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3545454257/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4373102791/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4490485671/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (356027/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (362309/262144) := imul_nn (356027/262144) (362309/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (1403/1024) (3141/262144) (by norm_num) hx4
  have hc4 : (1875790743/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2110763899/10000000000) := cos_encl2 _ (1403/1024) (isub (1875790743/10000000000) (2110763899/10000000000) (imul_nn (79728231/400000000) (1993348867/10000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-14676879/1250000000) (14676879/1250000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9774726609/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613949907/625000000) := sin_encl2 _ (1403/1024) (iadd (9774726609/10000000000) (613949907/625000000) (imul_nn (2449652711/2500000000) (9799314277/10000000000) pt21.2 hd4.1 (by norm_num)) (imul_px (-4776847/2000000000) (4776847/2000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (823590111/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (473526051/5000000000) := imul_nn (823590111/10000000000) (473526051/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4291719747/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4407447371/10000000000) := imul_nn (4291719747/10000000000) (4407447371/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18312609543/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18674323387/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13037925329/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13388418713/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-7878230179/10000000000) (-3719748813/5000000000) hM hS4 (by norm_num)
  have e2 := imul_nn (1277309247/1000000000) (2669315981/2000000000) hT hI4 (by norm_num)
  have e3 := icmul (823590111/2500000000) (473526051/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (1637844547/2000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (9695290687/10000000000) := iadd (1637844547/2000000000) (9695290687/10000000000) (iadd (4894862291/10000000000) (5907082279/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17940634661/10000000000) (18615966127/10000000000) hT hS4 (by norm_num)
  have f2 := imul_py (-1129647829/2000000000) (-1324164291/2500000000) hM hI4 (by norm_num)
  have f3 := icmul (4291719747/2500000000) (4407447371/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (5607502341/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (1774331571/2500000000) := isub (5607502341/10000000000) (1774331571/2500000000) (isub (929491673/400000000) (3033025659/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1637844547/2000000000)^2 ≤ PRe 4 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (5607502341/10000000000)^2 ≤ PIm 4 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 4 σ t (37/64) (19/32) (319/320) (3763779/8388608) (1637844547/2000000000) (5607502341/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (77/80) ≤ t) (h4 : t ≤ (319/320)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (77/80) ≤ t ∧ t ≤ (319/320) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (699561/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (724823/1048576) := imul_nn (699561/1048576) (724823/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1391/2048) (12631/1048576) (by norm_num) hx2
  have hc2 : (1540905389/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7856428451/10000000000) := cos_encl2 _ (1391/2048) (isub (1540905389/2000000000) (7856428451/10000000000) (imul_nn (1556039089/2000000000) (7780759951/10000000000) pt33.1 hd2.1 (by norm_num)) (imul_px (-151337/20000000) (151337/20000000) pt33.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6187519873/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6375427517/10000000000) := sin_encl2 _ (1391/2048) (iadd (6187519873/10000000000) (6375427517/10000000000) (imul_nn (6281245821/10000000000) (6281701569/10000000000) pt33.2 hd2.1 (by norm_num)) (imul_px (-23431487/2500000000) (23431487/2500000000) pt33.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4995766423/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1301453627/2500000000) := imul_nn (4995766423/10000000000) (1301453627/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1003027319/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4224475953/10000000000) := imul_nn (1003027319/2500000000) (4224475953/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14995766423/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3801453627/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1003027319/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4224475953/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (1108517/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1148379/1048576) := imul_nn (1108517/1048576) (1148379/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (551/512) (19931/1048576) (by norm_num) hx3
  have hc3 : (4578858383/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4914307031/10000000000) := cos_encl2 _ (551/512) (isub (4578858383/10000000000) (4914307031/10000000000) (imul_nn (2373076971/5000000000) (296688217/625000000) pt36.1 hd3.1 (by norm_num)) (imul_px (-167295559/10000000000) (167295559/10000000000) pt36.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (870965081/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (444585007/500000000) := sin_encl2 _ (551/512) (iadd (870965081/1000000000) (444585007/500000000) (imul_nn (8799880499/10000000000) (8801470451/10000000000) pt36.2 hd3.1 (by norm_num)) (imul_px (-90229689/10000000000) (90229689/10000000000) pt36.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2304391551/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2559597499/10000000000) := imul_nn (2304391551/10000000000) (2559597499/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2191642989/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (578900883/1250000000) := imul_nn (2191642989/5000000000) (578900883/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (8650078987/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17765412007/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4197697627/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8855683017/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (1398651/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1449093/1048576) := imul_nn (1398651/1048576) (1449093/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2781/2048) (25221/1048576) (by norm_num) hx4
  have hc4 : (1877110387/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (469582857/2000000000) := cos_encl2 _ (2781/2048) (isub (1877110387/10000000000) (469582857/2000000000) (imul_nn (1056103377/5000000000) (1056408959/5000000000) pt39.1 hd4.1 (by norm_num)) (imul_px (-235096367/10000000000) (235096367/10000000000) pt39.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9720605763/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (15351673/15625000) := sin_encl2 _ (2781/2048) (iadd (9720605763/10000000000) (15351673/15625000) (imul_nn (977142457/1000000000) (9774251913/10000000000) pt39.2 hd4.1 (by norm_num)) (imul_px (-50818807/10000000000) (50818807/10000000000) pt39.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (789227429/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (51544137/500000000) := imul_nn (789227429/10000000000) (51544137/500000000) hp4 hc4 (by norm_num)
  have hi4 : (4087009881/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4313826907/10000000000) := imul_nn (4087009881/10000000000) (4313826907/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (18089385403/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18796294747/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2496481027/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3292377481/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5 : (1624151/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1682345/1048576) := imul_nn (1624151/1048576) (1682345/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3229/2048) (29097/1048576) (by norm_num) hx5
  have hc5 : (-67224761/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (3419851/156250000) := cos_encl2 _ (3229/2048) (isub (-67224761/2000000000) (3419851/156250000) (imul_py (-58637959/10000000000) (-29307691/5000000000) pt42.1 hd5.1 (by norm_num)) (imul_px (-138742923/5000000000) (138742923/5000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9994350943/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2500363807/2500000000) := sin_encl2 _ (3229/2048) (iadd (9994350943/10000000000) (2500363807/2500000000) (imul_nn (2498994523/2500000000) (9999828079/10000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-1627149/10000000000) (1627149/10000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-129266499/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (84173207/10000000000) := imul_px (-129266499/10000000000) (84173207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (913772719/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3846359813/10000000000) := imul_nn (913772719/2500000000) (3846359813/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (2245014863/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9440233977/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (16137496011/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17015869737/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-7670190107/10000000000) (-6735044589/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1553233991/1000000000) (3392539029/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (-129266499/2000000000) (84173207/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1803954327/2500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10648516591/10000000000) := iadd (1803954327/2500000000) (10648516591/10000000000) (iadd (7862149803/10000000000) (2556912639/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3457322889/2000000000) (4705366623/2500000000) hT hS5 (by norm_num)
  have f2 := imul_py (-6912697081/10000000000) (-1512890251/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (913772719/500000000) (3846359813/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (64162131/156250000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7458709193/10000000000) := isub (64162131/156250000) (7458709193/10000000000) (isub (23338175449/10000000000) (25734163573/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1803954327/2500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (64162131/156250000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (5/8) (319/320) (3226091/8388608) (1803954327/2500000000) (64162131/156250000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (319/320) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (724209/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (724209/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1427/2048) (6415/1048576) (by norm_num) hx2
  have hc2 : (1907434609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7708404129/10000000000) := cos_encl2 _ (1427/2048) (isub (1907434609/2500000000) (7708404129/10000000000) (imul_nn (3834499761/5000000000) (7669143043/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-19630543/5000000000) (19630543/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6370456687/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464413671/10000000000) := sin_encl2 _ (1427/2048) (iadd (6370456687/10000000000) (6464413671/10000000000) (imul_nn (641737513/1000000000) (1604373807/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-46918443/10000000000) (46918443/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5110655167/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5219575483/10000000000) := imul_nn (5110655167/10000000000) (5219575483/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4267145939/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (109430871/250000000) := imul_nn (4267145939/10000000000) (109430871/250000000) hp2 hs2 (by norm_num)
  have hS2 : (15110655167/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15219575483/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4267145939/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (109430871/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (1148109/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1168179/1048576) := imul_nn (1148109/1048576) (1168179/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1131/1024) (10035/1048576) (by norm_num) hx3
  have hc3 : (220509561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (91627293/200000000) := cos_encl2 _ (1131/1024) (isub (220509561/500000000) (91627293/200000000) (imul_nn (4495674993/10000000000) (4495880877/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-85483773/10000000000) (85483773/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1111115603/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8975386127/10000000000) := sin_encl2 _ (1131/1024) (iadd (1111115603/1250000000) (8975386127/10000000000) (imul_nn (1116493869/1250000000) (8932359999/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-2689133/625000000) (2689133/625000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2336800041/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2469529923/10000000000) := imul_nn (2336800041/10000000000) (2469529923/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4709918201/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (967614949/2000000000) := imul_nn (4709918201/10000000000) (967614949/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (2180931901/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8844552703/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (448853207/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1843061917/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (362273/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (368607/262144) := imul_nn (362273/262144) (368607/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2855/2048) (3167/262144) (by norm_num) hx4
  have hc4 : (1639286963/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1877273663/10000000000) := cos_encl2 _ (2855/2048) (isub (1639286963/10000000000) (1877273663/10000000000) (imul_nn (1758216153/10000000000) (1758344473/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-11892919/1000000000) (11892919/1000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9822236297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9865440333/10000000000) := sin_encl2 _ (2855/2048) (iadd (9822236297/10000000000) (9865440333/10000000000) (imul_nn (4921739557/5000000000) (2461049379/2500000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-21242817/10000000000) (21242817/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (735510557/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (172146811/2000000000) := imul_nn (735510557/10000000000) (172146811/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (4407012719/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (904665167/2000000000) := imul_nn (4407012719/10000000000) (904665167/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3636593153/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (18549839461/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13384076859/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (686931771/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (1682185/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1682185/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1657/1024) (14583/1048576) (by norm_num) hx5
  have hc5 : (-612418581/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-167268059/5000000000) := cos_encl2 _ (1657/1024) (isub (-612418581/10000000000) (-167268059/5000000000) (imul_py (-236750123/5000000000) (-473454453/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-27783667/2000000000) (27783667/2000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9995368759/10000000000) := sin_encl2 _ (1657/1024) (iadd (9981232413/10000000000) (9995368759/10000000000) (imul_nn (4993908793/5000000000) (4994391793/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-6585173/10000000000) (6585173/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-123836273/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-131932211/10000000000) := imul_px (-123836273/5000000000) (-131932211/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (984083629/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4042298023/10000000000) := imul_nn (984083629/2500000000) (4042298023/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17935293219/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (73671629/40000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (138563291/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17780933443/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-4028917211/5000000000) (-3783225913/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (17266285089/10000000000) (901548891/500000000) hT hI5 (by norm_num)
  have e3 := icmul (-123836273/1000000000) (-131932211/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7970087937/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9804864939/10000000000) := iadd (7970087937/10000000000) (9804864939/10000000000) (iadd (9208450667/10000000000) (5232262997/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17879245427/10000000000) (18676909071/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3889579191/5000000000) (-1826762137/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (984083629/500000000) (4042298023/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (248740193/500000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6774394873/10000000000) := isub (248740193/500000000) (6774394873/10000000000) (isub (1007451759/400000000) (26456067453/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7970087937/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (248740193/500000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (9/16) (37/64) (649/640) (6784993/16777216) (7970087937/10000000000) (248740193/500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (319/320) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (724209/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (724209/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1427/2048) (6415/1048576) (by norm_num) hx2
  have hc2 : (1907434609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7708404129/10000000000) := cos_encl2 _ (1427/2048) (isub (1907434609/2500000000) (7708404129/10000000000) (imul_nn (3834499761/5000000000) (7669143043/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-19630543/5000000000) (19630543/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6370456687/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464413671/10000000000) := sin_encl2 _ (1427/2048) (iadd (6370456687/10000000000) (6464413671/10000000000) (imul_nn (641737513/1000000000) (1604373807/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-46918443/10000000000) (46918443/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1011120649/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (516335039/1000000000) := imul_nn (1011120649/2000000000) (516335039/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4221180289/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1082520853/2500000000) := imul_nn (4221180289/10000000000) (1082520853/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3011120649/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1516335039/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4221180289/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1082520853/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (1148109/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1168179/1048576) := imul_nn (1148109/1048576) (1168179/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1131/1024) (10035/1048576) (by norm_num) hx3
  have hc3 : (220509561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (91627293/200000000) := cos_encl2 _ (1131/1024) (isub (220509561/500000000) (91627293/200000000) (imul_nn (4495674993/10000000000) (4495880877/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-85483773/10000000000) (85483773/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1111115603/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8975386127/10000000000) := sin_encl2 _ (1131/1024) (iadd (1111115603/1250000000) (8975386127/10000000000) (imul_nn (1116493869/1250000000) (8932359999/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-2689133/625000000) (2689133/625000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (459405889/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2427499987/10000000000) := imul_nn (459405889/2000000000) (2427499987/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (4629758901/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4755733579/10000000000) := imul_nn (4629758901/10000000000) (4755733579/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1735263269/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17590850377/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (885093919/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9085816991/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (362273/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (368607/262144) := imul_nn (362273/262144) (368607/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2855/2048) (3167/262144) (by norm_num) hx4
  have hc4 : (1639286963/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1877273663/10000000000) := cos_encl2 _ (2855/2048) (isub (1639286963/10000000000) (1877273663/10000000000) (imul_nn (1758216153/10000000000) (1758344473/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-11892919/1000000000) (11892919/1000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9822236297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9865440333/10000000000) := sin_encl2 _ (2855/2048) (iadd (9822236297/10000000000) (9865440333/10000000000) (imul_nn (4921739557/5000000000) (2461049379/2500000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-21242817/10000000000) (21242817/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (719750077/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (168458061/2000000000) := imul_nn (719750077/10000000000) (168458061/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (134768109/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2213200161/5000000000) := imul_nn (134768109/312500000) (2213200161/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (18072382767/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9216570341/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6581759339/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (13512217313/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (1682185/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1682185/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1657/1024) (14583/1048576) (by norm_num) hx5
  have hc5 : (-612418581/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-167268059/5000000000) := cos_encl2 _ (1657/1024) (isub (-612418581/10000000000) (-167268059/5000000000) (imul_py (-236750123/5000000000) (-473454453/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-27783667/2000000000) (27783667/2000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9995368759/10000000000) := sin_encl2 _ (1657/1024) (iadd (9981232413/10000000000) (9995368759/10000000000) (imul_nn (4993908793/5000000000) (4994391793/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-6585173/10000000000) (6585173/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-241521901/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-25731161/2000000000) := imul_px (-241521901/10000000000) (-25731161/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (3838579547/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3941912497/10000000000) := imul_nn (3838579547/10000000000) (3941912497/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8915430433/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18304484877/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (680083929/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1745412981/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3861102279/5000000000) (-3621893613/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (4237241667/2500000000) (17699578511/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (-241521901/2000000000) (-25731161/400000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (1603830521/2000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (490625613/500000000) := iadd (1603830521/2000000000) (490625613/500000000) (iadd (922676211/1000000000) (2091158257/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (711005577/400000000) (1160118231/625000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3681730507/5000000000) (-6907102403/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3838579547/2000000000) (3941912497/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4972679343/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (269298199/400000000) := isub (4972679343/10000000000) (269298199/400000000) (isub (6170560457/2500000000) (2592535271/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (1603830521/2000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4972679343/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (37/64) (19/32) (649/640) (413531/1048576) (1603830521/2000000000) (4972679343/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (649/640) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨6, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (374905/524288) := imul_nn (368519/524288) (374905/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (363/512) (3193/524288) (by norm_num) hx2
  have hc2 : (1887610863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1525977171/2000000000) := cos_encl2 _ (363/512) (isub (1887610863/2500000000) (1525977171/2000000000) (imul_nn (118595223/156250000) (1518047007/2000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-1982541/500000000) (1982541/500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3232142859/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1311371603/2000000000) := sin_encl2 _ (363/512) (iadd (3232142859/5000000000) (1311371603/2000000000) (imul_nn (813813937/1250000000) (6510632237/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-23112889/5000000000) (23112889/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2528770361/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5166408569/10000000000) := imul_nn (2528770361/5000000000) (5166408569/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4329995777/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1109957871/2500000000) := imul_nn (4329995777/10000000000) (1109957871/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7528770361/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15166408569/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4329995777/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1109957871/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (584089/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594023/524288) := imul_nn (584089/524288) (594023/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2301/2048) (4967/524288) (by norm_num) hx3
  have hc3 : (529920519/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4410396453/10000000000) := cos_encl2 _ (2301/2048) (isub (529920519/1250000000) (4410396453/10000000000) (imul_nn (4324783257/10000000000) (1081244337/2500000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-17083821/2000000000) (17083821/2000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2243742901/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (362292967/400000000) := sin_encl2 _ (2301/2048) (iadd (2243742901/2500000000) (362292967/400000000) (imul_nn (4507972789/5000000000) (9016350201/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-20486987/5000000000) (20486987/5000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1123142493/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1188685779/5000000000) := imul_nn (1123142493/5000000000) (1188685779/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2377755631/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (610280309/1250000000) := imul_nn (2377755631/5000000000) (610280309/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (4325956427/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (17543780127/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (9085507039/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2330518489/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp22 rp23 h1 h2
  have hx4 : (736805/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (749531/524288) := imul_nn (736805/524288) (749531/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2903/2048) (6363/524288) (by norm_num) hx4
  have hc4 : (70355291/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (823550149/5000000000) := cos_encl2 _ (2903/2048) (isub (70355291/500000000) (823550149/5000000000) (imul_nn (1527046823/10000000000) (305431859/2000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-119941003/10000000000) (119941003/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863439137/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4950617791/5000000000) := sin_encl2 _ (2903/2048) (iadd (9863439137/10000000000) (4950617791/5000000000) (imul_nn (2470493361/2500000000) (395308051/400000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-18534307/10000000000) (18534307/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (63133619/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (755199067/10000000000) := imul_nn (63133619/1000000000) (755199067/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (442549949/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2269869017/5000000000) := imul_nn (442549949/1000000000) (2269869017/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (8967580949/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9149489597/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (13511006529/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1386181199/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp25 rp26 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870277/524288) := imul_nn (855675/524288) (870277/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3371/2048) (7301/524288) (by norm_num) hx5
  have hc5 : (-222537769/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612354301/10000000000) := cos_encl2 _ (3371/2048) (isub (-222537769/2500000000) (-612354301/10000000000) (imul_py (-93911139/1250000000) (-150243253/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-34715491/2500000000) (34715491/2500000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490077329/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4991100207/5000000000) := sin_encl2 _ (3371/2048) (iadd (2490077329/2500000000) (4991100207/5000000000) (imul_nn (1246346429/1250000000) (4985869149/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-2615529/2500000000) (2615529/2500000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-71998463/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-241496367/10000000000) := imul_px (-71998463/2000000000) (-241496367/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3928082999/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4036972519/10000000000) := imul_nn (3928082999/10000000000) (4036972519/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (17575169583/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (18057482827/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2179886191/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17898784509/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6 : (29769/16384) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (30279/16384) := imul_nn (29769/16384) (30279/16384) hT hL6 (by norm_num)
  have hd6 := dtrig _ (3753/2048) (255/16384) (by norm_num) hx6
  have hc6 : (-1368896997/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1218400877/5000000000) := cos_encl2 _ (3753/2048) (isub (-1368896997/5000000000) (-1218400877/5000000000) (imul_py (-2587454569/10000000000) (-2587141179/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_px (-6013577/400000000) (6013577/400000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (480900721/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (75779113/78125000) := sin_encl2 _ (3753/2048) (iadd (480900721/500000000) (75779113/78125000) (imul_nn (301821421/312500000) (2414863853/2500000000) pt55.2 hd6.1 (by norm_num)) (imul_nx (-10067763/2500000000) (10067763/2500000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (-99928847/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-1689201/19531250) := imul_px (-99928847/1000000000) (-1689201/19531250) hp6 hc6 (by norm_num)
  have hi6 : (3413630549/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (708075541/2000000000) := imul_nn (3413630549/10000000000) (708075541/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (16575881113/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3438522383/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (20852720077/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (10719581107/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-7521767713/10000000000) (-1748237461/2500000000) hM hS6 (by norm_num)
  have e2 := imul_nn (21145961453/10000000000) (11054568017/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-299786541/500000000) (-5067603/9765625) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (190711573/250000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (4963480359/5000000000) := iadd (190711573/250000000) (4963480359/5000000000) (iadd (681209687/500000000) (1511618619/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16808979441/10000000000) (8864940519/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-9379633469/10000000000) (-4398620641/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (10240891647/5000000000) (2124226623/1000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4363954493/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (6627731213/10000000000) := isub (4363954493/10000000000) (6627731213/10000000000) (isub (25606220723/10000000000) (27109514507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (190711573/250000000)^2 ≤ PRe 6 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4363954493/10000000000)^2 ≤ PIm 6 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 6 σ t (9/16) (37/64) (33/32) (6123645/16777216) (190711573/250000000) (4363954493/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx7 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (649/640) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp27 rp28 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (374905/524288) := imul_nn (368519/524288) (374905/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (363/512) (3193/524288) (by norm_num) hx2
  have hc2 : (1887610863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1525977171/2000000000) := cos_encl2 _ (363/512) (isub (1887610863/2500000000) (1525977171/2000000000) (imul_nn (118595223/156250000) (1518047007/2000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-1982541/500000000) (1982541/500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3232142859/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1311371603/2000000000) := sin_encl2 _ (363/512) (iadd (3232142859/5000000000) (1311371603/2000000000) (imul_nn (813813937/1250000000) (6510632237/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-23112889/5000000000) (23112889/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (5003060949/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1277689047/2500000000) := imul_nn (5003060949/10000000000) (1277689047/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (4283353109/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4392005767/10000000000) := imul_nn (4283353109/10000000000) (4392005767/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (15003060949/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3777689047/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4283353109/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4392005767/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp29 rp30 h1 h2
  have hx3 : (584089/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594023/524288) := imul_nn (584089/524288) (594023/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2301/2048) (4967/524288) (by norm_num) hx3
  have hc3 : (529920519/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4410396453/10000000000) := cos_encl2 _ (2301/2048) (isub (529920519/1250000000) (4410396453/10000000000) (imul_nn (4324783257/10000000000) (1081244337/2500000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-17083821/2000000000) (17083821/2000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2243742901/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (362292967/400000000) := sin_encl2 _ (2301/2048) (iadd (2243742901/2500000000) (362292967/400000000) (imul_nn (4507972789/5000000000) (9016350201/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-20486987/5000000000) (20486987/5000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2208054889/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1168455051/5000000000) := imul_nn (2208054889/10000000000) (1168455051/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4674576003/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4799149597/10000000000) := imul_nn (4674576003/10000000000) (4799149597/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8605557919/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1744766629/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1119741139/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2297788841/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp31 rp32 h1 h2
  have hx4 : (736805/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (749531/524288) := imul_nn (736805/524288) (749531/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2903/2048) (6363/524288) (by norm_num) hx4
  have hc4 : (70355291/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (823550149/5000000000) := cos_encl2 _ (2903/2048) (isub (70355291/500000000) (823550149/5000000000) (imul_nn (1527046823/10000000000) (305431859/2000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-119941003/10000000000) (119941003/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863439137/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4950617791/5000000000) := sin_encl2 _ (2903/2048) (iadd (9863439137/10000000000) (4950617791/5000000000) (imul_nn (2470493361/2500000000) (395308051/400000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-18534307/10000000000) (18534307/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (38612997/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (369508357/5000000000) := imul_nn (38612997/625000000) (369508357/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2165335063/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2221230421/5000000000) := imul_nn (2165335063/5000000000) (2221230421/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1782892379/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4546670751/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6644299619/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6816808103/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870277/524288) := imul_nn (855675/524288) (870277/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3371/2048) (7301/524288) (by norm_num) hx5
  have hc5 : (-222537769/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612354301/10000000000) := cos_encl2 _ (3371/2048) (isub (-222537769/2500000000) (-612354301/10000000000) (imul_py (-93911139/1250000000) (-150243253/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-34715491/2500000000) (34715491/2500000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490077329/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4991100207/5000000000) := sin_encl2 _ (3371/2048) (iadd (2490077329/2500000000) (4991100207/5000000000) (imul_nn (1246346429/1250000000) (4985869149/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-2615529/2500000000) (2615529/2500000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-175526173/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-58874761/2500000000) := imul_px (-175526173/5000000000) (-58874761/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (3830532949/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1968359623/5000000000) := imul_nn (3830532949/10000000000) (1968359623/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (4369467861/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (448779599/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17119132187/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4392583863/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3786577867/5000000000) (-3550192637/5000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (17359869983/10000000000) (3623881687/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (-175526173/1000000000) (-58874761/500000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (8031452519/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (9841527941/10000000000) := iadd (8031452519/10000000000) (9841527941/10000000000) (iadd (9786714249/10000000000) (11019023161/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17723654011/10000000000) (18512158459/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7412485269/10000000000) (-139092949/200000000) hM hI5 (by norm_num)
  have f3 := icmul (3830532949/2000000000) (1968359623/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4994705231/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (6771978983/10000000000) := isub (4994705231/10000000000) (6771978983/10000000000) (isub (24678301461/10000000000) (1620290233/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (8031452519/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4994705231/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (37/64) (19/32) (33/32) (413531/1048576) (8031452519/10000000000) (4994705231/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (319/320) ≤ t) (h4 : t ≤ (649/640)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (319/320) ≤ t ∧ t ≤ (649/640) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (724209/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (737039/1048576) := imul_nn (724209/1048576) (737039/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1427/2048) (6415/1048576) (by norm_num) hx2
  have hc2 : (1907434609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7708404129/10000000000) := cos_encl2 _ (1427/2048) (isub (1907434609/2500000000) (7708404129/10000000000) (imul_nn (3834499761/5000000000) (7669143043/10000000000) pt45.1 hd2.1 (by norm_num)) (imul_px (-19630543/5000000000) (19630543/5000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (6370456687/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6464413671/10000000000) := sin_encl2 _ (1427/2048) (iadd (6370456687/10000000000) (6464413671/10000000000) (imul_nn (641737513/1000000000) (1604373807/2500000000) pt45.2 hd2.1 (by norm_num)) (imul_px (-46918443/10000000000) (46918443/10000000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2473636043/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (255386543/500000000) := imul_nn (2473636043/5000000000) (255386543/500000000) hp2 hc2 (by norm_num)
  have hi2 : (826145819/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4283439821/10000000000) := imul_nn (826145819/2000000000) (4283439821/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7473636043/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (755386543/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (826145819/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4283439821/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (1148109/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1168179/1048576) := imul_nn (1148109/1048576) (1168179/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1131/1024) (10035/1048576) (by norm_num) hx3
  have hc3 : (220509561/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (91627293/200000000) := cos_encl2 _ (1131/1024) (isub (220509561/500000000) (91627293/200000000) (imul_nn (4495674993/10000000000) (4495880877/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-85483773/10000000000) (85483773/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1111115603/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8975386127/10000000000) := sin_encl2 _ (1131/1024) (iadd (1111115603/1250000000) (8975386127/10000000000) (imul_nn (1116493869/1250000000) (8932359999/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_px (-2689133/625000000) (2689133/625000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (443901363/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (298273221/1250000000) := imul_nn (443901363/2000000000) (298273221/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2795943/6250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4674794581/10000000000) := imul_nn (2795943/6250000) (4674794581/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (17166778901/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4373479157/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1720847579/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4479117201/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (362273/262144) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (368607/262144) := imul_nn (362273/262144) (368607/262144) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2855/2048) (3167/262144) (by norm_num) hx4
  have hc4 : (1639286963/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1877273663/10000000000) := cos_encl2 _ (2855/2048) (isub (1639286963/10000000000) (1877273663/10000000000) (imul_nn (1758216153/10000000000) (1758344473/10000000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-11892919/1000000000) (11892919/1000000000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9822236297/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (9865440333/10000000000) := sin_encl2 _ (2855/2048) (iadd (9822236297/10000000000) (9865440333/10000000000) (imul_nn (4921739557/5000000000) (2461049379/2500000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-21242817/10000000000) (21242817/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (689235031/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (412120883/5000000000) := imul_nn (689235031/10000000000) (412120883/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4129740243/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2165775859/5000000000) := imul_nn (4129740243/10000000000) (2165775859/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (4464003483/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (9159079197/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (6366989069/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (332244653/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5 : (1682185/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1711351/1048576) := imul_nn (1682185/1048576) (1711351/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (1657/1024) (14583/1048576) (by norm_num) hx5
  have hc5 : (-612418581/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-167268059/5000000000) := cos_encl2 _ (1657/1024) (isub (-612418581/10000000000) (-167268059/5000000000) (imul_py (-236750123/5000000000) (-473454453/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_px (-27783667/2000000000) (27783667/2000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (9981232413/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9995368759/10000000000) := sin_encl2 _ (1657/1024) (iadd (9981232413/10000000000) (9995368759/10000000000) (imul_nn (4993908793/5000000000) (4994391793/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-6585173/10000000000) (6585173/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-58880987/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-7646569/625000000) := imul_px (-58880987/2500000000) (-7646569/625000000) hp5 hc5 (by norm_num)
  have hi5 : (456286653/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3844019079/10000000000) := imul_nn (456286653/1250000000) (3844019079/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (68830039/39062500) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1819581329/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8192135681/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (17133805199/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-147840983/200000000) (-206490117/312500000) hM hS5 (by norm_num)
  have e2 := imul_nn (16333070513/10000000000) (3474949867/2000000000) hT hI5 (by norm_num)
  have e3 := icmul (-58880987/500000000) (-7646569/125000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (7763401623/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10155340071/10000000000) := iadd (7763401623/10000000000) (10155340071/10000000000) (iadd (8941021363/10000000000) (10767065591/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (548919561/312500000) (3690338383/2000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-6960608363/10000000000) (-9600159/15625000) hM hI5 (by norm_num)
  have f3 := icmul (456286653/250000000) (3844019079/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4489432317/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (3580417079/5000000000) := isub (4489432317/10000000000) (3580417079/5000000000) (isub (740922741/312500000) (12706150139/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (7763401623/10000000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4489432317/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (5/8) (649/640) (3226091/8388608) (7763401623/10000000000) (4489432317/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx9 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (649/640) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  refine ⟨5, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (649/640) ≤ t ∧ t ≤ (33/32) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp34 rp35 h1 h2
  have hx2 : (368519/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (374905/524288) := imul_nn (368519/524288) (374905/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (363/512) (3193/524288) (by norm_num) hx2
  have hc2 : (1887610863/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1525977171/2000000000) := cos_encl2 _ (363/512) (isub (1887610863/2500000000) (1525977171/2000000000) (imul_nn (118595223/156250000) (1518047007/2000000000) pt51.1 hd2.1 (by norm_num)) (imul_px (-1982541/500000000) (1982541/500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (3232142859/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1311371603/2000000000) := sin_encl2 _ (363/512) (iadd (3232142859/5000000000) (1311371603/2000000000) (imul_nn (813813937/1250000000) (6510632237/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_px (-23112889/5000000000) (23112889/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4895855663/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (5055703203/10000000000) := imul_nn (4895855663/10000000000) (5055703203/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4191569679/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (86893903/200000000) := imul_nn (4191569679/10000000000) (86893903/200000000) hp2 hs2 (by norm_num)
  have hS2 : (14895855663/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (15055703203/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4191569679/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (86893903/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp37 rp38 h1 h2
  have hx3 : (584089/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (594023/524288) := imul_nn (584089/524288) (594023/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2301/2048) (4967/524288) (by norm_num) hx3
  have hc3 : (529920519/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4410396453/10000000000) := cos_encl2 _ (2301/2048) (isub (529920519/1250000000) (4410396453/10000000000) (imul_nn (4324783257/10000000000) (1081244337/2500000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-17083821/2000000000) (17083821/2000000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (2243742901/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (362292967/400000000) := sin_encl2 _ (2301/2048) (iadd (2243742901/2500000000) (362292967/400000000) (imul_nn (4507972789/5000000000) (9016350201/10000000000) pt52.2 hd3.1 (by norm_num)) (imul_px (-20486987/5000000000) (20486987/5000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (2133535069/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (459427531/2000000000) := imul_nn (2133535069/10000000000) (459427531/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (903362673/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4717471691/10000000000) := imul_nn (903362673/2000000000) (4717471691/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (4257347683/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8676420429/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2177095761/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9062166841/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4 : (736805/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (749531/524288) := imul_nn (736805/524288) (749531/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (2903/2048) (6363/524288) (by norm_num) hx4
  have hc4 : (70355291/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (823550149/5000000000) := cos_encl2 _ (2903/2048) (isub (70355291/500000000) (823550149/5000000000) (imul_nn (1527046823/10000000000) (305431859/2000000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-119941003/10000000000) (119941003/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (9863439137/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (4950617791/5000000000) := sin_encl2 _ (2903/2048) (iadd (9863439137/10000000000) (4950617791/5000000000) (imul_nn (2470493361/2500000000) (395308051/400000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-18534307/10000000000) (18534307/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (295807459/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (361590557/5000000000) := imul_nn (295807459/5000000000) (361590557/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4147063897/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2173634047/5000000000) := imul_nn (4147063897/10000000000) (2173634047/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (352420113/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4519005493/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (12855446941/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2681886987/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp43 rp44 h1 h2
  have hx5 : (855675/524288) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (870277/524288) := imul_nn (855675/524288) (870277/524288) hT hL5 (by norm_num)
  have hd5 := dtrig _ (3371/2048) (7301/524288) (by norm_num) hx5
  have hc5 : (-222537769/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-612354301/10000000000) := cos_encl2 _ (3371/2048) (isub (-222537769/2500000000) (-612354301/10000000000) (imul_py (-93911139/1250000000) (-150243253/2000000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-34715491/2500000000) (34715491/2500000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (2490077329/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4991100207/5000000000) := sin_encl2 _ (3371/2048) (iadd (2490077329/2500000000) (4991100207/5000000000) (imul_nn (1246346429/1250000000) (4985869149/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-2615529/2500000000) (2615529/2500000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (-85583579/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-223947571/10000000000) := imul_px (-85583579/2500000000) (-223947571/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3642641319/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3838954797/10000000000) := imul_nn (3642641319/10000000000) (3838954797/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (8639335667/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17852074401/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (824904413/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4312097433/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3626202613/5000000000) (-25918007/40000000) hM hS5 (by norm_num)
  have e2 := imul_nn (8365046313/5000000000) (2223425239/1250000000) hT hI5 (by norm_num)
  have e3 := icmul (-85583579/500000000) (-223947571/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (388300791/500000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (10188162307/10000000000) := iadd (388300791/500000000) (10188162307/10000000000) (iadd (47388437/50000000) (5653950081/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17521652649/10000000000) (18409951727/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-7007158329/10000000000) (-6186783097/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (3642641319/2000000000) (3838954797/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (4513661761/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (7203903461/10000000000) := isub (4513661761/10000000000) (7203903461/10000000000) (isub (11854217873/5000000000) (3177138757/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (388300791/500000000)^2 ≤ PRe 5 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (4513661761/10000000000)^2 ≤ PIm 5 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 5 σ t (19/32) (5/8) (33/32) (3226091/8388608) (388300791/500000000) (4513661761/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (77/80) ≤ t) (h4 : t ≤ (33/32)) : ZC σ t := by
  rcases le_total t (319/320) with g1 | g1
  · 
    rcases le_total σ (19/32) with g2 | g2
    · 
      rcases le_total t (627/640) with g3 | g3
      · 
        exact bx0 σ t h1 g2 h3 g3
      · 
        rcases le_total σ (37/64) with g4 | g4
        · 
          exact bx1 σ t h1 g4 g3 g1
        · 
          exact bx2 σ t g4 g2 g3 g1
    · 
      exact bx3 σ t g2 h2 h3 g1
  · 
    rcases le_total σ (19/32) with g5 | g5
    · 
      rcases le_total t (649/640) with g6 | g6
      · 
        rcases le_total σ (37/64) with g7 | g7
        · 
          exact bx4 σ t h1 g7 g1 g6
        · 
          exact bx5 σ t g7 g5 g1 g6
      · 
        rcases le_total σ (37/64) with g8 | g8
        · 
          exact bx6 σ t h1 g8 g6 h4
        · 
          exact bx7 σ t g8 g5 g6 h4
    · 
      rcases le_total t (649/640) with g9 | g9
      · 
        exact bx8 σ t g5 h2 g1 g9
      · 
        exact bx9 σ t g5 h2 g9 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/16) ≤ s.re → s.re ≤ (5/8) → (77/80) ≤ |s.im| → |s.im| ≤ (33/32) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) (by linarith) (cover s.re |s.im| h1 h2 h0 h3)

end RB_T110_c28
end EM

#print axioms EM.RB_T110_c28.zeta_ne_zero_rect
