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

namespace RB_kk_a90_T6_c48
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

theorem logb10 : (230258509299311/100000000000000) ≤ Real.log (((10:ℕ)):ℝ) ∧ Real.log (((10:ℕ)):ℝ) ≤ (1151292546497469/500000000000000) :=
  log_next 9 (by norm_num) 40 (549306144333821/250000000000000) (2197224577337111/1000000000000000) (230258509299311/100000000000000) (1151292546497469/500000000000000) logb9.1 logb9.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb11 : (1198947636398717/500000000000000) ≤ Real.log (((11:ℕ)):ℝ) ∧ Real.log (((11:ℕ)):ℝ) ≤ (2397895272799263/1000000000000000) :=
  log_next 10 (by norm_num) 40 (230258509299311/100000000000000) (1151292546497469/500000000000000) (1198947636398717/500000000000000) (2397895272799263/1000000000000000) logb10.1 logb10.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb12 : (2484906649787063/1000000000000000) ≤ Real.log (((12:ℕ)):ℝ) ∧ Real.log (((12:ℕ)):ℝ) ≤ (2484906649788893/1000000000000000) :=
  log_next 11 (by norm_num) 40 (1198947636398717/500000000000000) (2397895272799263/1000000000000000) (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) logb11.1 logb11.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb13 : (2564949357460599/1000000000000000) ≤ Real.log (((13:ℕ)):ℝ) ∧ Real.log (((13:ℕ)):ℝ) ≤ (256494935746243/100000000000000) :=
  log_next 12 (by norm_num) 40 (2484906649787063/1000000000000000) (2484906649788893/1000000000000000) (2564949357460599/1000000000000000) (256494935746243/100000000000000) logb12.1 logb12.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb14 : (32988216620179/12500000000000) ≤ Real.log (((14:ℕ)):ℝ) ∧ Real.log (((14:ℕ)):ℝ) ≤ (329882166202019/125000000000000) :=
  log_next 13 (by norm_num) 40 (2564949357460599/1000000000000000) (256494935746243/100000000000000) (32988216620179/12500000000000) (329882166202019/125000000000000) logb13.1 logb13.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb15 : (2708050201101271/1000000000000000) ≤ Real.log (((15:ℕ)):ℝ) ∧ Real.log (((15:ℕ)):ℝ) ≤ (10578321098059/3906250000000) :=
  log_next 14 (by norm_num) 40 (32988216620179/12500000000000) (329882166202019/125000000000000) (2708050201101271/1000000000000000) (10578321098059/3906250000000) logb14.1 logb14.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb16 : (1386294361119421/500000000000000) ≤ Real.log (((16:ℕ)):ℝ) ∧ Real.log (((16:ℕ)):ℝ) ≤ (693147180560169/250000000000000) :=
  log_next 15 (by norm_num) 40 (2708050201101271/1000000000000000) (10578321098059/3906250000000) (1386294361119421/500000000000000) (693147180560169/250000000000000) logb15.1 logb15.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb17 : (708303336013819/250000000000000) ≤ Real.log (((17:ℕ)):ℝ) ∧ Real.log (((17:ℕ)):ℝ) ≤ (2833213344057111/1000000000000000) :=
  log_next 16 (by norm_num) 40 (1386294361119421/500000000000000) (693147180560169/250000000000000) (708303336013819/250000000000000) (2833213344057111/1000000000000000) logb16.1 logb16.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb18 : (361296469736903/125000000000000) ≤ Real.log (((18:ℕ)):ℝ) ∧ Real.log (((18:ℕ)):ℝ) ≤ (144518587894853/50000000000000) :=
  log_next 17 (by norm_num) 40 (708303336013819/250000000000000) (2833213344057111/1000000000000000) (361296469736903/125000000000000) (144518587894853/50000000000000) logb17.1 logb17.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4754086451/5000000000) ≤ Real.cos (5789/2048) ∧ Real.cos (5789/2048) ≤ (-9508172901/10000000000)) ∧ ((774380723/2500000000) ≤ Real.sin (5789/2048) ∧ Real.sin (5789/2048) ≤ (3097522893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 10 10 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4495345/8388608) :=
  rpow_hi 2 (by norm_num) (9/10) 9 10 (4495345/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2298467659/10000000000) ≤ Real.cos (1147/256) ∧ Real.cos (1147/256) ≤ (-1149233829/5000000000)) ∧ ((-9732268309/10000000000) ≤ Real.sin (1147/256) ∧ Real.sin (1147/256) ≤ (-2433067077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 10 10 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780227/2097152) :=
  rpow_hi 3 (by norm_num) (9/10) 9 10 (780227/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4040535193/5000000000) ≤ Real.cos (5789/1024) ∧ Real.cos (5789/1024) ≤ (8081070387/10000000000)) ∧ ((-2945178323/5000000000) ≤ Real.sin (5789/1024) ∧ Real.sin (5789/1024) ≤ (-1178071329/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 10 10 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (4817993/16777216) :=
  rpow_hi 4 (by norm_num) (9/10) 9 10 (4817993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((4804874537/5000000000) ≤ Real.cos (6721/1024) ∧ Real.cos (6721/1024) ≤ (384389963/400000000)) ∧ ((2766355493/10000000000) ≤ Real.sin (6721/1024) ∧ Real.sin (6721/1024) ≤ (1383177747/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 10 10 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1970685/8388608) :=
  rpow_hi 5 (by norm_num) (9/10) 9 10 (1970685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2600007589/5000000000) ≤ Real.cos (14965/2048) ∧ Real.cos (14965/2048) ≤ (5200015179/10000000000)) ∧ ((8541653361/10000000000) ≤ Real.sin (14965/2048) ∧ Real.sin (14965/2048) ≤ (4270826681/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 10 10 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (3344907/16777216) :=
  rpow_hi 6 (by norm_num) (9/10) 9 10 (3344907/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-50921769/625000000) ≤ Real.cos (4063/512) ∧ Real.cos (4063/512) ≤ (-814748303/10000000000)) ∧ ((1993350799/2000000000) ≤ Real.sin (4063/512) ∧ Real.sin (4063/512) ≤ (2491688499/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 7 (by norm_num) (1) 10 10 (2396743/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1455801/8388608) :=
  rpow_hi 7 (by norm_num) (9/10) 9 10 (1455801/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-732383749/1250000000) ≤ Real.cos (17367/2048) ∧ Real.cos (17367/2048) ≤ (-585906999/1000000000)) ∧ ((1620756599/2000000000) ≤ Real.sin (17367/2048) ∧ Real.sin (17367/2048) ≤ (2025945749/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 8 (by norm_num) (1) 10 10 (1048575/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2581899/16777216) :=
  rpow_hi 8 (by norm_num) (9/10) 9 10 (2581899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-8941223721/10000000000) ≤ Real.cos (18351/2048) ∧ Real.cos (18351/2048) ≤ (-4470611857/5000000000)) ∧ ((279889197/625000000) ≤ Real.sin (18351/2048) ∧ Real.sin (18351/2048) ≤ (4478227159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 9 (by norm_num) (1) 10 10 (1864133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2322213/16777216) :=
  rpow_hi 9 (by norm_num) (9/10) 9 10 (2322213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9994000551/10000000000) ≤ Real.cos (19231/2048) ∧ Real.cos (19231/2048) ≤ (-9994000511/10000000000)) ∧ ((346343119/10000000000) ≤ Real.sin (19231/2048) ∧ Real.sin (19231/2048) ≤ (346343159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 10 (by norm_num) (1) 10 10 (1677719/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (2112129/16777216) :=
  rpow_hi 10 (by norm_num) (9/10) 9 10 (2112129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-9379830057/10000000000) ≤ Real.cos (20027/2048) ∧ Real.cos (20027/2048) ≤ (-1875965971/2000000000)) ∧ ((-3466812897/10000000000) ≤ Real.sin (20027/2048) ∧ Real.sin (20027/2048) ≤ (-433351587/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 11 (by norm_num) (1) 10 10 (1525199/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (969253/8388608) :=
  rpow_hi 11 (by norm_num) (9/10) 9 10 (969253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-3795030819/5000000000) ≤ Real.cos (10377/1024) ∧ Real.cos (10377/1024) ≤ (-7590060803/10000000000)) ∧ ((-6510835563/10000000000) ≤ Real.sin (10377/1024) ∧ Real.sin (10377/1024) ≤ (-813854341/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1398099/16777216) ≤ (((12:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 12 (by norm_num) (1) 10 10 (1398099/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1792493/16777216) :=
  rpow_hi 12 (by norm_num) (9/10) 9 10 (1792493/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5103688071/10000000000) ≤ Real.cos (10711/1024) ∧ Real.cos (10711/1024) ≤ (-1275921277/2500000000)) ∧ ((-1074944903/1250000000) ≤ Real.sin (10711/1024) ∧ Real.sin (10711/1024) ≤ (-8599556261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1290553/16777216) ≤ (((13:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 13 (by norm_num) (1) 10 10 (1290553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (833953/8388608) :=
  rpow_hi 13 (by norm_num) (9/10) 9 10 (833953/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2312554889/10000000000) ≤ Real.cos (22041/2048) ∧ Real.cos (22041/2048) ≤ (-2312545631/10000000000)) ∧ ((-4864468689/5000000000) ≤ Real.sin (22041/2048) ∧ Real.sin (22041/2048) ≤ (-243223203/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (599185/8388608) ≤ (((14:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 14 (by norm_num) (1) 10 10 (599185/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (780145/8388608) :=
  rpow_hi 14 (by norm_num) (9/10) 9 10 (780145/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((241751279/5000000000) ≤ Real.cos (11309/1024) ∧ Real.cos (11309/1024) ≤ (60441073/1250000000)) ∧ ((-4994159077/5000000000) ≤ Real.sin (11309/1024) ∧ Real.sin (11309/1024) ≤ (-9988292129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1118479/16777216) ≤ (((15:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 15 (by norm_num) (1) 10 10 (1118479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1466353/16777216) :=
  rpow_hi 15 (by norm_num) (9/10) 9 10 (1466353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1532669459/5000000000) ≤ Real.cos (23157/2048) ∧ Real.cos (23157/2048) ≤ (1532702839/5000000000)) ∧ ((-9518619371/10000000000) ≤ Real.sin (23157/2048) ∧ Real.sin (23157/2048) ≤ (-9518552611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (524287/8388608) ≤ (((16:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 16 (by norm_num) (1) 10 10 (524287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1383607/16777216) :=
  rpow_hi 16 (by norm_num) (9/10) 9 10 (1383607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((5300090619/10000000000) ≤ Real.cos (23663/2048) ∧ Real.cos (23663/2048) ≤ (662531139/1250000000)) ∧ ((-4239968457/5000000000) ≤ Real.sin (23663/2048) ∧ Real.sin (23663/2048) ≤ (-423988921/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (986893/16777216) ≤ (((17:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 17 (by norm_num) (1) 10 10 (986893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1310137/16777216) :=
  rpow_hi 17 (by norm_num) (9/10) 9 10 (1310137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((1422814301/2000000000) ≤ Real.cos (6035/512) ∧ Real.cos (6035/512) ≤ (7114423639/10000000000)) ∧ ((-7027739881/10000000000) ≤ Real.sin (6035/512) ∧ Real.sin (6035/512) ≤ (-7027387747/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (932065/16777216) ≤ (((18:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 18 (by norm_num) (1) 10 10 (932065/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (311111/4194304) :=
  rpow_hi 18 (by norm_num) (9/10) 9 10 (311111/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((8479661109/10000000000) ≤ Real.cos (1537/128) ∧ Real.cos (1537/128) ≤ (4240200333/5000000000)) ∧ ((-5300059911/10000000000) ≤ Real.sin (1537/128) ∧ Real.sin (1537/128) ≤ (-1059864071/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (883009/16777216) ≤ (((19:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 19 (by norm_num) (1) 10 10 (883009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1185339/16777216) :=
  rpow_hi 19 (by norm_num) (9/10) 9 10 (1185339/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((4697055739/5000000000) ≤ Real.cos (6255/512) ∧ Real.cos (6255/512) ≤ (4697793099/5000000000)) ∧ ((-856453091/2500000000) ≤ Real.sin (6255/512) ∧ Real.sin (6255/512) ≤ (-856084411/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (419429/8388608) ≤ (((20:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 20 (by norm_num) (1) 10 10 (419429/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((9/10):ℝ)) ≤ (1131863/16777216) :=
  rpow_hi 20 (by norm_num) (9/10) 9 10 (1131863/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (1)) (h3 : (129/32) ≤ t) (h4 : t ≤ (33/8)) : ZC σ t := by
  refine ⟨20, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (129/32) ≤ t ∧ t ≤ (33/8) := ⟨h3, h4⟩
  have hM : (-1/10) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (4495345/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (2929813/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2998123/1048576) := imul_nn (2929813/1048576) (2998123/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5789/2048) (34155/1048576) (by norm_num) hx2
  have hc2 : (-960906773/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-587639629/625000000) := cos_encl2 _ (5789/2048) (isub (-960906773/1000000000) (-587639629/625000000) (imul_py (-4754086451/5000000000) (-2375782223/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-25223707/2500000000) (25223707/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2786172377/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3407230197/10000000000) := sin_encl2 _ (5789/2048) (iadd (2786172377/10000000000) (3407230197/10000000000) (imul_nn (3095879681/10000000000) (3097522893/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-38713413/1250000000) (38713413/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2574686681/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4701115911/10000000000) := imul_px (-2574686681/5000000000) (-4701115911/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (43533933/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1825889973/10000000000) := imul_nn (43533933/312500000) (1825889973/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2425313319/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5298884089/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (43533933/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1825889973/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (780227/2097152) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (4643913/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4752311/1048576) := imul_nn (4643913/1048576) (4752311/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1147/256) (54199/1048576) (by norm_num) hx3
  have hc3 : (-560302207/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1792353909/10000000000) := cos_encl2 _ (1147/256) (isub (-560302207/2000000000) (-1792353909/10000000000) (imul_py (-2298467659/10000000000) (-459079457/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-31440211/625000000) (31440211/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-615691997/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9600463963/10000000000) := sin_encl2 _ (1147/256) (iadd (-615691997/625000000) (-9600463963/10000000000) (imul_py (-9732268309/10000000000) (-4859633803/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-118803643/10000000000) (118803643/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-1042277599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-597451053/10000000000) := imul_px (-1042277599/10000000000) (-597451053/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-3665004881/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-3200153319/10000000000) := imul_px (-3665004881/10000000000) (-3200153319/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3808349039/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1175358259/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-90876761/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-687131673/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4817993/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4 : (5859627/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (5996245/1048576) := imul_nn (5859627/1048576) (5996245/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (5789/1024) (68309/1048576) (by norm_num) hx4
  have hc4 : (153603971/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1692958991/2000000000) := cos_encl2 _ (5789/1024) (isub (153603971/200000000) (1692958991/2000000000) (imul_nn (4031961559/5000000000) (8081070387/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-47965571/1250000000) (47965571/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (-6416794251/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-5351420259/10000000000) := sin_encl2 _ (5789/1024) (iadd (-6416794251/10000000000) (-5351420259/10000000000) (imul_py (-2945178323/5000000000) (-734732233/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-105287521/2000000000) (105287521/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1920048721/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2430875471/10000000000) := imul_nn (1920048721/10000000000) (2430875471/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-921370679/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-668927213/5000000000) := imul_px (-921370679/5000000000) (-668927213/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (17901243/31250000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (7132308507/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-4114660383/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (-678029443/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1970685/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5 : (6803183/1048576) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (6961425/1048576) := imul_nn (6803183/1048576) (6961425/1048576) hT hL5 (by norm_num)
  have hd5 := dtrig _ (6721/1024) (79121/1048576) (by norm_num) hx5
  have hc5 : (1171706881/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (9818486271/10000000000) := cos_encl2 _ (6721/1024) (isub (1171706881/1250000000) (9818486271/10000000000) (imul_nn (2395598061/2500000000) (384389963/400000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-52184299/2500000000) (52184299/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5 : (1016685139/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3491465507/10000000000) := sin_encl2 _ (6721/1024) (iadd (1016685139/5000000000) (3491465507/10000000000) (imul_nn (2758480291/10000000000) (1383177747/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-725110013/10000000000) (725110013/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hr5 : (93736489/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (72081177/312500000) := imul_nn (93736489/500000000) (72081177/312500000) hp5 hc5 (by norm_num)
  have hi5 : (101668447/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (820228899/10000000000) := imul_nn (101668447/2500000000) (820228899/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (380156377/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9438906171/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (-741597319/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (-1891888873/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3344907/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6 : (946737/131072) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (968783/131072) := imul_nn (946737/131072) (968783/131072) hT hL6 (by norm_num)
  have hd6 := dtrig _ (14965/2048) (11023/131072) (by norm_num) hx6
  have hc6 : (2231641701/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5918358113/10000000000) := cos_encl2 _ (14965/2048) (isub (2231641701/5000000000) (5918358113/10000000000) (imul_nn (161925823/312500000) (5200015179/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_px (-359171467/5000000000) (359171467/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6 : (1614826469/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (4489484241/5000000000) := sin_encl2 _ (14965/2048) (iadd (1614826469/2000000000) (4489484241/5000000000) (imul_nn (1702289493/2000000000) (4270826681/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-5466439/125000000) (5466439/125000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hr6 : (743879857/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (147494357/1250000000) := imul_nn (743879857/10000000000) (147494357/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (16821093/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (1790154847/10000000000) := imul_nn (16821093/125000000) (1790154847/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (8347007397/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (10618861027/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (-472459831/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (-50867013/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2396743/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1455801/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7 : (4112627/524288) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (4208397/524288) := imul_nn (4112627/524288) (4208397/524288) hT hL7 (by norm_num)
  have hd7 := dtrig _ (4063/512) (47885/524288) (by norm_num) hx7
  have hc7 : (-1725045727/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (98947349/10000000000) := cos_encl2 _ (4063/512) (isub (-1725045727/10000000000) (98947349/10000000000) (imul_py (-50921769/625000000) (-405675037/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-910297423/10000000000) (910297423/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7 : (1970153999/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10041167721/10000000000) := sin_encl2 _ (4063/512) (iadd (1970153999/2000000000) (10041167721/10000000000) (imul_nn (248129593/250000000) (2491688499/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2976549/400000000) (2976549/400000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hr7 : (-149686533/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (8585909/5000000000) := imul_px (-149686533/5000000000) (8585909/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (703625799/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (871297241/5000000000) := imul_nn (703625799/5000000000) (871297241/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (8047634331/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2127206569/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (-955047557/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (205107557/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1048575/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2581899/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8 : (8789441/1048576) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (8994367/1048576) := imul_nn (8789441/1048576) (8994367/1048576) hT hL8 (by norm_num)
  have hd8 := dtrig _ (17367/2048) (102463/1048576) (by norm_num) hx8
  have hc8 : (-3325470969/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5039225433/10000000000) := cos_encl2 _ (17367/2048) (isub (-3325470969/5000000000) (-5039225433/10000000000) (imul_py (-732383749/1250000000) (-5831097379/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-395935973/5000000000) (395935973/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8 : (3746283379/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4338154911/5000000000) := sin_encl2 _ (17367/2048) (iadd (3746283379/5000000000) (4338154911/5000000000) (imul_nn (504068349/625000000) (2025945749/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-286263413/5000000000) (286263413/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hr8 : (-1023534557/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-314951289/5000000000) := imul_px (-1023534557/10000000000) (-314951289/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (936569951/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1335224847/10000000000) := imul_nn (936569951/10000000000) (1335224847/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (3512049887/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10006130267/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (-9238803/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2976085303/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1864133/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2322213/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9 : (9287601/1048576) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (9503823/1048576) := imul_nn (9287601/1048576) (9503823/1048576) hT hL9 (by norm_num)
  have hd9 := dtrig _ (18351/2048) (108111/1048576) (by norm_num) hx9
  have hc9 : (-9402940961/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8431983139/10000000000) := cos_encl2 _ (18351/2048) (isub (-9402940961/10000000000) (-8431983139/10000000000) (imul_py (-8941223721/10000000000) (-8893700379/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_px (-11542931/250000000) (11542931/250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9 : (3532560843/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (1350022831/2500000000) := sin_encl2 _ (18351/2048) (iadd (3532560843/10000000000) (1350022831/2500000000) (imul_nn (278401563/625000000) (4478227159/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-184372833/2000000000) (184372833/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hr9 : (-650752537/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-468442977/5000000000) := imul_px (-650752537/5000000000) (-468442977/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (78501263/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (373725959/5000000000) := imul_nn (78501263/2000000000) (373725959/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (57225947/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9069244313/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (374028709/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3723537221/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1677719/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2112129/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10 : (9732997/1048576) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (9959547/1048576) := imul_nn (9732997/1048576) (9959547/1048576) hT hL10 (by norm_num)
  have hd10 := dtrig _ (19231/2048) (113275/1048576) (by norm_num) hx10
  have hc10 : (-10031415123/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9898271287/10000000000) := cos_encl2 _ (19231/2048) (isub (-10031415123/10000000000) (-9898271287/10000000000) (imul_py (-9994000551/10000000000) (-9935685859/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-9353643/2500000000) (9353643/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10 : (-735304259/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (356492409/2500000000) := sin_encl2 _ (19231/2048) (iadd (-735304259/10000000000) (356492409/2500000000) (imul_nn (172161109/5000000000) (346343159/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_nx (-1079626477/10000000000) (1079626477/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hr10 : (-1262881923/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (-494912797/5000000000) := imul_px (-1262881923/10000000000) (-494912797/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-46284719/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (89759583/5000000000) := imul_px (-46284719/5000000000) (89759583/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (4459712777/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (8079418719/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (281459271/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3903056387/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1525199/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (969253/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11 : (10135849/1048576) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (10371799/1048576) := imul_nn (10135849/1048576) (10371799/1048576) hT hL11 (by norm_num)
  have hd11 := dtrig _ (20027/2048) (117975/1048576) (by norm_num) hx11
  have hc11 : (-1221235029/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-8930412679/10000000000) := cos_encl2 _ (20027/2048) (isub (-1221235029/1250000000) (-8930412679/10000000000) (imul_py (-9379830057/10000000000) (-4660231427/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_nx (-15602007/400000000) (15602007/400000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11 : (-4522135021/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2389548353/10000000000) := sin_encl2 _ (20027/2048) (iadd (-4522135021/10000000000) (-2389548353/10000000000) (imul_py (-3466812897/10000000000) (-3444870477/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-263830531/2500000000) (263830531/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hr11 : (-564425333/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-811854391/10000000000) := imul_px (-564425333/5000000000) (-811854391/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (-104501079/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (-108615659/5000000000) := imul_px (-104501079/2000000000) (-108615659/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3330862111/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (908445541/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (-60261531/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3685825069/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1398099/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1792493/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12 : (10503879/1048576) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (10748217/1048576) := imul_nn (10503879/1048576) (10748217/1048576) hT hL12 (by norm_num)
  have hd12 := dtrig _ (10377/1024) (122169/1048576) (by norm_num) hx12
  have hc12 : (-2087158857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3389985783/5000000000) := cos_encl2 _ (10377/1024) (isub (-2087158857/2500000000) (-3389985783/5000000000) (imul_py (-3795030819/5000000000) (-1884636339/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_nx (-75857379/1000000000) (75857379/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12 : (-115549209/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (-5582330417/10000000000) := sin_encl2 _ (10377/1024) (iadd (-115549209/156250000) (-5582330417/10000000000) (imul_py (-6510835563/10000000000) (-646664423/1000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-884313813/10000000000) (884313813/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hr12 : (-178395159/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-564996687/10000000000) := imul_px (-178395159/2000000000) (-564996687/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (-790104479/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (-18607737/400000000) := imul_px (-790104479/10000000000) (-18607737/400000000) hp12 hs12 (by norm_num)
  have hS12 : (609721579/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6702567641/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (-1031150603/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (805157911/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1290553/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (833953/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13 : (10841757/1048576) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (11094371/1048576) := imul_nn (10841757/1048576) (11094371/1048576) hT hL13 (by norm_num)
  have hd13 := dtrig _ (10711/1024) (126307/1048576) (by norm_num) hx13
  have hc13 : (-3069777179/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2015396321/5000000000) := cos_encl2 _ (10711/1024) (isub (-3069777179/5000000000) (-2015396321/5000000000) (imul_py (-5103688071/10000000000) (-5066658929/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-1035866287/10000000000) (1035866287/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13 : (-9214327757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-495149983/625000000) := sin_encl2 _ (10711/1024) (iadd (-9214327757/10000000000) (-495149983/625000000) (imul_py (-1074944903/1250000000) (-8537168261/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-614768533/10000000000) (614768533/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hr13 : (-610363457/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-310060473/10000000000) := imul_px (-610363457/10000000000) (-310060473/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-229010471/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-304707191/5000000000) := imul_px (-229010471/2500000000) (-304707191/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (1828522859/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (199765849/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (-1947192487/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1305608631/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (599185/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (780145/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14 : (2788767/262144) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2853729/262144) := imul_nn (2788767/262144) (2853729/262144) hT hL14 (by norm_num)
  have hd14 := dtrig _ (22041/2048) (32481/262144) (by norm_num) hx14
  have hc14 : (-703604129/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1089328203/10000000000) := cos_encl2 _ (22041/2048) (isub (-703604129/2000000000) (-1089328203/10000000000) (imul_py (-2312554889/10000000000) (-2294793959/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-301366439/2500000000) (301366439/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14 : (-10015474913/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9367708929/10000000000) := sin_encl2 _ (22041/2048) (iadd (-10015474913/10000000000) (-9367708929/10000000000) (imul_py (-4864468689/5000000000) (-150847601/156250000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-57307507/2000000000) (57307507/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hr14 : (-327177789/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-7780899/1000000000) := imul_px (-327177789/10000000000) (-7780899/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-116430561/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-66912063/1000000000) := imul_px (-116430561/1250000000) (-66912063/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (150134507/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (3157349089/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-115145479/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (242762079/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1118479/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1466353/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15 : (11447123/1048576) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (11713709/1048576) := imul_nn (11447123/1048576) (11713709/1048576) hT hL15 (by norm_num)
  have hd15 := dtrig _ (11309/1024) (133293/1048576) (by norm_num) hx15
  have hc15 : (-395050019/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1753224717/10000000000) := cos_encl2 _ (11309/1024) (isub (-395050019/5000000000) (1753224717/10000000000) (imul_nn (95919219/2000000000) (60441073/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1269696133/10000000000) (1269696133/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15 : (-2009956679/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-9846126411/10000000000) := sin_encl2 _ (11309/1024) (iadd (-2009956679/2000000000) (-9846126411/10000000000) (imul_py (-4994159077/5000000000) (-2476897913/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-61465241/10000000000) (61465241/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hr15 : (-69055889/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (76617191/5000000000) := imul_px (-69055889/10000000000) (76617191/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-439182819/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-328203607/5000000000) := imul_px (-439182819/5000000000) (-328203607/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1432289181/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (80849157/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-3757002613/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (642844709/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (524287/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1383607/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16 : (2929983/262144) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2998209/262144) := imul_nn (2929983/262144) (2998209/262144) hT hL16 (by norm_num)
  have hd16 := dtrig _ (23157/2048) (34113/262144) (by norm_num) hx16
  have hc16 : (1800719419/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2152035463/5000000000) := cos_encl2 _ (23157/2048) (isub (1800719419/10000000000) (2152035463/5000000000) (imul_nn (3039384667/10000000000) (1532702839/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_nx (-38708289/312500000) (38708289/312500000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16 : (-4958761483/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-9039055351/10000000000) := sin_encl2 _ (23157/2048) (iadd (-4958761483/5000000000) (-9039055351/10000000000) (imul_py (-9518619371/10000000000) (-4718979473/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-79780719/2000000000) (79780719/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hr16 : (112544749/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (354954163/10000000000) := imul_nn (112544749/10000000000) (354954163/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (-408946103/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-564939881/10000000000) := imul_px (-408946103/5000000000) (-564939881/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (154483393/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (6822886723/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4574894819/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (720749537/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (986893/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1310137/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17 : (2994049/262144) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (3063679/262144) := imul_nn (2994049/262144) (3063679/262144) hT hL17 (by norm_num)
  have hd17 := dtrig _ (23663/2048) (34815/262144) (by norm_num) hx17
  have hc17 : (4127139457/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1285291677/2000000000) := cos_encl2 _ (23663/2048) (isub (4127139457/10000000000) (1285291677/2000000000) (imul_nn (525334873/1000000000) (662531139/1250000000) pt45.1 hd17.1 (by norm_num)) (imul_nx (-1126209273/10000000000) (1126209273/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17 : (-9183856031/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (-3850537757/5000000000) := sin_encl2 _ (23663/2048) (iadd (-9183856031/10000000000) (-3850537757/5000000000) (imul_py (-4239968457/5000000000) (-8404994631/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-703919117/10000000000) (703919117/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hr17 : (121386201/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (250921873/5000000000) := imul_nn (121386201/5000000000) (250921873/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (-358584809/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (-56625437/1250000000) := imul_px (-358584809/5000000000) (-56625437/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (446901583/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (7324730469/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (-5292064437/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (267746041/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (932065/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (311111/4194304) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18 : (12217415/1048576) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (12501945/1048576) := imul_nn (12217415/1048576) (12501945/1048576) hT hL18 (by norm_num)
  have hd18 := dtrig _ (6035/512) (142265/1048576) (by norm_num) hx18
  have hc18 : (1523777553/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (806790857/1000000000) := cos_encl2 _ (6035/512) (isub (1523777553/2500000000) (806790857/1000000000) (imul_nn (7048595143/10000000000) (7114423639/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_nx (-953484931/10000000000) (953484931/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18 : (-1598597117/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5997463499/10000000000) := sin_encl2 _ (6035/512) (iadd (-1598597117/2000000000) (-5997463499/10000000000) (imul_py (-7027739881/10000000000) (-6962709203/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_px (-120655713/1250000000) (120655713/1250000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hr18 : (67723261/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (119686847/2000000000) := imul_nn (67723261/2000000000) (119686847/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (-592876849/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (-333191503/10000000000) := imul_px (-592876849/10000000000) (-333191503/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (2126222637/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (247598897/312500000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (-2942470643/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (-32722731/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (883009/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1185339/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19 : (12446355/1048576) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (12735853/1048576) := imul_nn (12446355/1048576) (12735853/1048576) hT hL19 (by norm_num)
  have hd19 := dtrig _ (1537/128) (144749/1048576) (by norm_num) hx19
  have hc19 : (7667228667/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (143938109/156250000) := cos_encl2 _ (1537/128) (isub (7667228667/10000000000) (143938109/156250000) (imul_nn (8398866977/10000000000) (4240200333/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-73163831/1000000000) (73163831/1000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19 : (-1617680821/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4078165107/10000000000) := sin_encl2 _ (1537/128) (iadd (-1617680821/2500000000) (-4078165107/10000000000) (imul_py (-5300059911/10000000000) (-16402589/31250000) pt51.2 hd19.1 (by norm_num)) (imul_px (-1170663373/10000000000) (1170663373/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hr19 : (100884317/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (650846307/10000000000) := imul_nn (100884317/2500000000) (650846307/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-228583833/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-214639693/10000000000) := imul_px (-228583833/5000000000) (-214639693/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (505951981/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (8574011011/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (-792763619/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (-56017031/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (419429/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1131863/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20 : (12662811/1048576) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (12957669/1048576) := imul_nn (12662811/1048576) (12957669/1048576) hT hL20 (by norm_num)
  have hd20 := dtrig _ (6255/512) (147429/1048576) (by norm_num) hx20
  have hc20 : (4409796363/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (197545057/200000000) := cos_encl2 _ (6255/512) (isub (4409796363/5000000000) (197545057/200000000) (imul_nn (4650629689/5000000000) (4697793099/5000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-120416663/2500000000) (120416663/2500000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20 : (-949364949/2000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1034739427/5000000000) := sin_encl2 _ (6255/512) (iadd (-949364949/2000000000) (-1034739427/5000000000) (imul_py (-856453091/2500000000) (-678098247/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_px (-1321012381/10000000000) (1321012381/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hr20 : (110244541/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (666361871/10000000000) := imul_nn (110244541/2500000000) (666361871/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-320241171/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-103473597/10000000000) := imul_px (-320241171/10000000000) (-103473597/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (2970738069/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (4620186441/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (-6662350123/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (-11986211/312500000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_py (-924037289/10000000000) (0) hM hS20 (by norm_num)
  have e2 := imul_px (-13741097129/5000000000) (-1546221219/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (110244541/125000000) (666361871/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (-19586668267/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (11781016201/10000000000) := iadd (-19586668267/10000000000) (11781016201/10000000000) (iadd (-28406231547/10000000000) (-1546221219/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37424337/31250000) (38116538139/10000000000) hT hS20 (by norm_num)
  have f2 := imul_nx (0) (666235013/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-320241171/500000000) (-103473597/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (13379024767/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (44521361559/10000000000) := isub (13379024767/10000000000) (44521361559/10000000000) (isub (11309552827/10000000000) (38116538139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (0)^2 ≤ PRe 20 σ t ^ 2 := sq_lo_zero
  have hdI : (13379024767/10000000000)^2 ≤ PIm 20 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 20 σ t (9/10) (1) (33/8) (1131863/16777216) (0) (13379024767/10000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (9/10) ≤ σ) (h2 : σ ≤ (1)) (h3 : (129/32) ≤ t) (h4 : t ≤ (33/8)) : ZC σ t := by
  exact bx0 σ t h1 h2 h3 h4

theorem zeta_ne_zero_rect (s : ℂ) : (9/10) ≤ s.re → s.re < 1 → (129/32) ≤ |s.im| → |s.im| ≤ (33/8) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le h0 h3)

end RB_kk_a90_T6_c48
end EM

#print axioms EM.RB_kk_a90_T6_c48.zeta_ne_zero_rect
