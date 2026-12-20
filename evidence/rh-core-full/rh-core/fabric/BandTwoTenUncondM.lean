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

noncomputable def Rr (σ t : ℝ) : ℝ := (σ-1) + (2:ℝ)^(-σ)*((σ+1)*Real.cos (t*Real.log 2) + t*Real.sin (t*Real.log 2))
noncomputable def Ii (σ t : ℝ) : ℝ := t + (2:ℝ)^(-σ)*(t*Real.cos (t*Real.log 2) - (σ+1)*Real.sin (t*Real.log 2))
def CN2 (σ t : ℝ) : Prop := (σ^2+t^2)*((σ-1)^2+t^2)*((2:ℝ)^(-σ))^2 < σ^2*(Rr σ t^2 + Ii σ t^2)

theorem CN2_of_abs (σ t : ℝ) (h : CN2 σ |t|) : CN2 σ t := by
  unfold CN2 Rr Ii at *
  rcases abs_cases t with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1] at h; exact h
  · rw [h1] at h
    simp only [neg_mul, Real.cos_neg, Real.sin_neg, sq_abs, neg_sq] at h ⊢
    nlinarith [h]

theorem w_eq (s : ℂ) : (2:ℂ)^(-s) = ⟨(2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2), -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2))⟩ := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hre : (Complex.log 2).re = Real.log 2 := by
    rw [Complex.log_re]; simp
  have him : (Complex.log 2).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg (x := 2) (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]
theorem zeta_ne_zero_N2 (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) (hC : CN2 s.re s.im) :
    riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt 2 (by norm_num) s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  set w : ℂ := (2:ℂ)^(-s) with hw
  have h2 : (2:ℂ)^(1-s) = 2*w := by
    rw [hw, Complex.cpow_sub _ _ (by norm_num), Complex.cpow_neg, Complex.cpow_one]; ring
  have h3 : (1:ℂ)/(((1:ℕ):ℂ)+1)^s = w := by
    rw [hw, Complex.cpow_neg]; norm_num
  have hsum : ∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + ((2:ℕ) : ℂ) ^ (1 - s) / (s - 1)
      = ((s - 1) + w * (s + 1)) / (s - 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h2]
    simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one] 
    rw [h3]
    field_simp
    ring
  rw [hsum, norm_div]
  have hwre : w.re = (2:ℝ)^(-s.re)*Real.cos (s.im*Real.log 2) := by rw [hw, w_eq]
  have hwim : w.im = -((2:ℝ)^(-s.re)*Real.sin (s.im*Real.log 2)) := by rw [hw, w_eq]
  have hQ : ‖(s - 1) + w * (s + 1)‖^2 = Rr s.re s.im ^2 + Ii s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.one_im, hwre, hwim]
    unfold Rr Ii
    ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  simp only [Nat.cast_ofNat]
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have : (‖s‖ * 2 ^ (-s.re) * ‖s - 1‖)^2 = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((2:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold CN2 at hC
  linarith
theorem two_rpow_lo (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * 2^k ≤ 1) :
    q ≤ (2:ℝ)^(-((k:ℝ)/m)) := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  have hp : 0 ≤ (2:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / 2^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem two_rpow_hi (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * 2^k) :
    (2:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have h2 : (0:ℝ) < 2^k := by positivity
  have e : ((2:ℝ)^(-((k:ℝ)/m)))^m = 1 / 2^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / 2^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem sqaux (a σ R Iv Rl Il : ℝ) (ha : 0 ≤ a) (h1 : a * Rl ≤ σ * R) (h2 : a * Il ≤ σ * Iv)
    (h3 : 0 ≤ a * Rl) (h4 : 0 ≤ a * Il) : a^2*(Rl^2 + Il^2) ≤ σ^2*(R^2+Iv^2) := by
  have e1 := pow_le_pow_left₀ h3 h1 2
  have e2 := pow_le_pow_left₀ h4 h2 2
  rw [mul_pow] at e1 e2 
  rw [mul_pow] at e1 e2
  nlinarith

set_option maxHeartbeats 4000000 in
theorem box2 (a b τ0 τ1 r0 r1 clo elo k Rlo : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr0' : r0 ≤ (2:ℝ)^(-b)) (hr1 : (2:ℝ)^(-a) ≤ r1)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (b+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (a-1) + (a+1)*r0*clo + r0*elo)
    (hnum : r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) < a^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : a ≤ σ) (h2 : σ ≤ b) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  unfold CN2 Rr Ii
  have hL0 : (693/1000:ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 < 6932/10000 := by have := Real.log_two_lt_d9; linarith
  set L := Real.log 2 with hL
  set r : ℝ := (2:ℝ)^(-σ) with hr
  have hrlo : r0 ≤ r := le_trans hr0' (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have hrhi : r ≤ r1 := le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hr1
  have hτpos : 0 ≤ τ := le_trans hτ0 h3
  set x := τ * L with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ τ1 * (6932/10000) := by rw [hx]; nlinarith
  have hx1 : x ≤ 1 := by linarith
  -- cos bound
  have hc : clo ≤ Real.cos x := by
    have := Real.one_sub_sq_div_two_le_cos (x := x)
    have : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have hs1 : Real.sin x ≤ x := Real.sin_le hx0
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [Real.pi_gt_three])
  have hs2 : x - x^3/4 ≤ Real.sin x := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (Real.sin_gt_sub_cube h hx1).le
  -- e' = τ sin x lower bound
  have he : elo ≤ τ * Real.sin x := by
    have h5 : τ * (x - x^3/4) ≤ τ * Real.sin x := by gcongr
    have h6 : τ * (x - x^3/4) = τ^2 * L * (1 - x^2/4) := by rw [hx]; ring
    have h7 : x^2 ≤ (τ1 * (6932/10000))^2 := by gcongr
    have h8 : τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - x^2/4) := by
      have hpos : 0 ≤ 1 - (τ1*(6932/10000))^2/4 := by nlinarith
      have : 1 - (τ1*(6932/10000))^2/4 ≤ 1 - x^2/4 := by linarith
      calc τ0^2 * (693/1000) * (1 - (τ1*(6932/10000))^2/4) ≤ τ^2 * L * (1 - (τ1*(6932/10000))^2/4) := by gcongr
        _ ≤ _ := by gcongr
    linarith
  have hR' : Rlo ≤ (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : (a+1)*r0*clo ≤ (σ+1)*r*Real.cos x := by
      calc (a+1)*r0*clo ≤ (σ+1)*r*clo := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hrlo hr0.le (by linarith)) hclo0
        _ ≤ (σ+1)*r*Real.cos x := mul_le_mul_of_nonneg_left hc (mul_nonneg (by linarith) hrpos.le)
    have e2 : r0*elo ≤ r*(τ*Real.sin x) := mul_le_mul hrlo he helo0 hrpos.le
    have e3 : (σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x) = (σ-1) + (σ+1)*r*Real.cos x + r*(τ*Real.sin x) := by ring
    rw [e3]; linarith
  have hI' : τ0 * k ≤ τ + r*(τ*Real.cos x - (σ+1)*Real.sin x) := by
    have hrpos0 : 0 < r := lt_of_lt_of_le hr0 hrlo
    have e1 : r0*clo ≤ r*Real.cos x := mul_le_mul hrlo hc hclo0 hrpos0.le
    have hrpos : 0 < r := hrpos0
    have hs1' : 0 < σ + 1 := by linarith
    have e2 : (σ+1)*r*L ≤ (b+1)*r1*(6932/10000) := by
      have a1 : (σ+1)*r ≤ (b+1)*r1 := mul_le_mul (by linarith) hrhi hrpos.le (by linarith)
      have a2 : 0 ≤ (σ+1)*r := by positivity
      calc (σ+1)*r*L ≤ (σ+1)*r*(6932/10000) := mul_le_mul_of_nonneg_left hL1.le a2
        _ ≤ _ := mul_le_mul_of_nonneg_right a1 (by norm_num)
    have e3 : τ * ((σ+1)*r*L) ≥ (σ+1)*r*Real.sin x := by
      have : (σ+1)*r*Real.sin x ≤ (σ+1)*r*x := mul_le_mul_of_nonneg_left hs1 (by positivity)
      have h9 : τ * ((σ+1)*r*L) = (σ+1)*r*x := by rw [hx]; ring
      linarith
    have e4 : τ * k ≤ τ * (1 + r*Real.cos x - (σ+1)*r*L) := by
      apply mul_le_mul_of_nonneg_left _ hτpos; linarith
    have e5 : τ0 * k ≤ τ * k := mul_le_mul_of_nonneg_right h3 hk0
    have e6 : τ * (1 + r*Real.cos x - (σ+1)*r*L) = τ + r*(τ*Real.cos x) - τ * ((σ+1)*r*L) := by ring
    have e7 : r*(τ*Real.cos x - (σ+1)*Real.sin x) = r*(τ*Real.cos x) - (σ+1)*r*Real.sin x := by ring
    rw [e7]; linarith
  have hRq : a * Rlo ≤ σ * ((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x)) := by
    exact mul_le_mul h1 hR' hR0 (by linarith)
  have hIq : a * (τ0*k) ≤ σ * (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x)) := by
    exact mul_le_mul h1 hI' (mul_nonneg hτ0 hk0) (by linarith)
  have hsq : a^2*(Rlo^2 + (τ0*k)^2) ≤ σ^2 * (((σ-1) + r*((σ+1)*Real.cos x + τ*Real.sin x))^2 + (τ + r*(τ*Real.cos x - (σ+1)*Real.sin x))^2) := by
    exact sqaux a σ _ _ Rlo (τ0*k) ha.le hRq hIq (mul_nonneg ha.le hR0) (mul_nonneg ha.le (mul_nonneg hτ0 hk0))
  have hlhs : (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ r1^2*(b^2+τ1^2)*((1-a)^2+τ1^2) := by
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hrlo
    have hr' : r^2 ≤ r1^2 := pow_le_pow_left₀ hrpos.le hrhi 2
    have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
    have hτ2 : τ^2 ≤ τ1^2 := pow_le_pow_left₀ hτpos h4 2
    have hs3 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : σ^2+τ^2 ≤ b^2+τ1^2 := by linarith
    have e2 : (σ-1)^2+τ^2 ≤ (1-a)^2+τ1^2 := by nlinarith
    have e0 : 0 ≤ (σ-1)^2+τ^2 := by positivity
    have e00 : 0 ≤ σ^2+τ^2 := by positivity
    calc (σ^2+τ^2)*((σ-1)^2+τ^2)*r^2 ≤ ((b^2+τ1^2)*((1-a)^2+τ1^2))*r1^2 :=
          mul_le_mul (mul_le_mul e1 e2 e0 (by positivity)) hr' (by positivity) (by positivity)
      _ = _ := by ring
  linarith
theorem box2n (ka kb : ℕ) (τ0 τ1 r0 r1 clo elo k Rlo : ℝ)
    (ha : 0 < ka) (hab : ka ≤ kb) (hb : kb < 64)
    (hτ0 : 0 ≤ τ0) (hτ : τ0 ≤ τ1) (hτ1 : τ1 ≤ 1)
    (hr0 : 0 < r0) (hr1 : 0 < r1) (hr0' : r0^64 * 2^kb ≤ 1) (hr1' : 1 ≤ r1^64 * 2^ka)
    (hclo : clo ≤ 1 - (τ1*(6932/10000))^2/2) (hclo0 : 0 ≤ clo)
    (helo : elo ≤ τ0^2*(693/1000)*(1 - (τ1*(6932/10000))^2/4)) (helo0 : 0 ≤ elo)
    (hk : k ≤ 1 + r0*clo - (((kb:ℝ)/64)+1)*r1*(6932/10000)) (hk0 : 0 ≤ k)
    (hR0 : 0 ≤ Rlo) (hR : Rlo ≤ (((ka:ℝ)/64)-1) + (((ka:ℝ)/64)+1)*r0*clo + r0*elo)
    (hnum : r1^2*((((kb:ℝ)/64))^2+τ1^2)*((1-((ka:ℝ)/64))^2+τ1^2) < ((ka:ℝ)/64)^2*(Rlo^2 + (τ0*k)^2))
    (σ τ : ℝ) (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) (h3 : τ0 ≤ τ) (h4 : τ ≤ τ1) : CN2 σ τ := by
  have hka : (0:ℝ) < ka := by exact_mod_cast ha
  have hkab : (ka:ℝ) ≤ kb := by exact_mod_cast hab
  have hkb : (kb:ℝ) < 64 := by exact_mod_cast hb
  have hlo := two_rpow_lo r0 kb 64 hr0.le (by norm_num) (by exact_mod_cast hr0')
  have hhi := two_rpow_hi r1 ka 64 hr1.le (by norm_num) (by exact_mod_cast hr1')
  exact box2 ((ka:ℝ)/64) ((kb:ℝ)/64) τ0 τ1 r0 r1 clo elo k Rlo (by positivity) (by gcongr) (by rw [div_lt_one (by norm_num)]; exact hkb) hτ0 hτ hτ1 hr0 hlo hhi hclo hclo0 helo helo0 hk hk0 hR0 hR hnum σ τ h1 h2 h3 h4
theorem strip2_b0 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 32 40 0 (27/200) (648417/1000000) (707109/1000000) (2489053/2500000) 0 (8490547/10000000) (936733/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b1 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/200)) : CN2 σ τ :=
  box2n 40 48 0 (27/200) (594601/1000000) (324211/500000) (2489053/2500000) 0 (4026983/5000000) (5869957/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 32 36 (27/200) (81/400) (5417/8000) (707109/1000000) (9901477/10000000) (125677/10000000) (9045663/10000000) (1028381/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b3 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (81/400)) : CN2 σ τ :=
  box2n 36 40 (27/200) (81/400) (648417/1000000) (67713/100000) (9901477/10000000) (125677/10000000) (1758551/2000000) (5738187/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b4 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 32 36 (81/400) (27/100) (5417/8000) (707109/1000000) (614053/625000) (70421/2500000) (359751/400000) (516971/1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b5 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/400) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 36 40 (81/400) (27/100) (648417/1000000) (67713/100000) (614053/625000) (70421/2500000) (8743067/10000000) (1440427/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b6 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/200) ≤ τ) (h4 : τ ≤ (27/100)) : CN2 σ τ :=
  box2n 40 48 (27/200) (27/100) (594601/1000000) (324211/500000) (614053/625000) (125193/10000000) (7975857/10000000) (5817469/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b7 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 32 36 (27/100) (27/80) (5417/8000) (707109/1000000) (389053/400000) (124571/2500000) (8927063/10000000) (5216307/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b8 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (27/80)) : CN2 σ τ :=
  box2n 36 40 (27/100) (27/80) (648417/1000000) (67713/100000) (389053/400000) (124571/2500000) (8679183/10000000) (5802337/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b9 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (297/800)) : CN2 σ τ :=
  box2n 32 36 (27/80) (297/800) (5417/8000) (707109/1000000) (9668853/10000000) (7763/100000) (8888147/10000000) (1069237/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b10 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (297/800) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 32 36 (297/800) (81/200) (5417/8000) (707109/1000000) (2401477/2500000) (936317/10000000) (4422763/5000000) (1347651/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b11 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (27/80) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 36 40 (27/80) (81/200) (648417/1000000) (67713/100000) (2401477/2500000) (96727/1250000) (8601103/10000000) (1464749/2500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b12 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (27/100) ≤ τ) (h4 : τ ≤ (81/200)) : CN2 σ τ :=
  box2n 40 48 (27/100) (81/200) (594601/1000000) (324211/500000) (2401477/2500000) (247621/5000000) (313827/400000) (1165191/2000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b13 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 32 34 (81/200) (351/800) (43247/62500) (707109/1000000) (9537489/10000000) (555203/5000000) (9093787/10000000) (2833787/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b14 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (351/800)) : CN2 σ τ :=
  box2n 34 36 (81/200) (351/800) (5417/8000) (691957/1000000) (9537489/10000000) (555203/5000000) (560207/625000) (2976653/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b15 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 32 34 (351/800) (189/400) (43247/62500) (707109/1000000) (9463597/10000000) (81141/625000) (4521329/5000000) (5720863/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b16 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (351/800) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 34 36 (351/800) (189/400) (5417/8000) (691957/1000000) (9463597/10000000) (81141/625000) (4456639/5000000) (6003889/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b17 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (189/400)) : CN2 σ τ :=
  box2n 36 40 (81/200) (189/400) (648417/1000000) (67713/100000) (9463597/10000000) (553103/5000000) (4254413/5000000) (296517/500000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b18 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (783/1600)) : CN2 σ τ :=
  box2n 32 34 (189/400) (783/1600) (43247/62500) (707109/1000000) (4712299/5000000) (1502653/10000000) (1126959/1250000) (5821817/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b19 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 32 33 (783/1600) (81/160) (699487/1000000) (707109/1000000) (9384231/10000000) (1608553/10000000) (9135039/10000000) (5971383/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b20 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (783/1600) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 33 34 (783/1600) (81/160) (43247/62500) (174873/250000) (9384231/10000000) (1608553/10000000) (566787/625000) (6110907/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b21 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (81/160)) : CN2 σ τ :=
  box2n 34 36 (189/400) (81/160) (5417/8000) (691957/1000000) (9384231/10000000) (1499531/10000000) (4429769/5000000) (6057887/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b22 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 32 33 (81/160) (837/1600) (699487/1000000) (707109/1000000) (291953/312500) (858847/5000000) (4552923/5000000) (187623/312500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b23 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (837/1600)) : CN2 σ τ :=
  box2n 33 34 (81/160) (837/1600) (43247/62500) (174873/250000) (291953/312500) (858847/5000000) (9039713/10000000) (3071329/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b24 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (1701/3200)) : CN2 σ τ :=
  box2n 32 33 (837/1600) (1701/3200) (699487/1000000) (707109/1000000) (1864223/2000000) (229011/1250000) (909089/1000000) (6061519/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b25 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1701/3200) ≤ τ) (h4 : τ ≤ (3429/6400)) : CN2 σ τ :=
  box2n 32 33 (1701/3200) (3429/6400) (699487/1000000) (707109/1000000) (1163787/1250000) (378121/2000000) (4541661/5000000) (60911/100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b26 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3429/6400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 32 33 (3429/6400) (27/50) (699487/1000000) (707109/1000000) (145303/156250) (1919649/10000000) (1815139/2000000) (243999/400000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b27 (σ τ : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (837/1600) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 33 34 (837/1600) (27/50) (43247/62500) (174873/250000) (145303/156250) (457507/2500000) (9009887/10000000) (6175183/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b28 (σ τ : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (81/160) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 34 36 (81/160) (27/50) (5417/8000) (691957/1000000) (145303/156250) (856933/5000000) (8802091/10000000) (3057527/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b29 (σ τ : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (189/400) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 36 40 (189/400) (27/50) (648417/1000000) (67713/100000) (145303/156250) (186621/1250000) (525147/625000) (6014759/10000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

theorem strip2_b30 (σ τ : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (81/200) ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ :=
  box2n 40 48 (81/200) (27/50) (594601/1000000) (324211/500000) (145303/156250) (548437/5000000) (383171/500000) (2943761/5000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ τ (by push_cast; linarith) (by push_cast; linarith) h3 h4

set_option maxHeartbeats 8000000 in
theorem strip2 (σ τ : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : 0 ≤ τ) (h4 : τ ≤ (27/50)) : CN2 σ τ := by
  rcases le_total τ (27/100) with hh | hh
  · 
    rcases le_total τ (27/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        exact strip2_b0 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b1 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (81/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b2 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b3 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b4 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b5 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b6 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    rcases le_total τ (81/200) with hh | hh
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (27/80) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            exact strip2_b7 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b8 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (297/800) with hh | hh
            · 
              exact strip2_b9 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              exact strip2_b10 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b11 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b12 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      rcases le_total σ (5/8) with hh | hh
      · 
        rcases le_total τ (189/400) with hh | hh
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (351/800) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b13 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b14 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                exact strip2_b15 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b16 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b17 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (9/16) with hh | hh
          · 
            rcases le_total τ (81/160) with hh | hh
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (783/1600) with hh | hh
                · 
                  exact strip2_b18 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b19 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b20 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b21 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
            · 
              rcases le_total σ (17/32) with hh | hh
              · 
                rcases le_total τ (837/1600) with hh | hh
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    exact strip2_b22 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b23 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                · 
                  rcases le_total σ (33/64) with hh | hh
                  · 
                    rcases le_total τ (1701/3200) with hh | hh
                    · 
                      exact strip2_b24 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                    · 
                      rcases le_total τ (3429/6400) with hh | hh
                      · 
                        exact strip2_b25 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                      · 
                        exact strip2_b26 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
                  · 
                    exact strip2_b27 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
              · 
                exact strip2_b28 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact strip2_b29 σ τ (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact strip2_b30 σ τ (by linarith) (by linarith) (by linarith) (by linarith)

theorem zeta_ne_zero_low2 (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re < 1) (h3 : |s.im| ≤ 27/50) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  by_cases hs : s.re ≤ 3/4
  · exact zeta_ne_zero_N2 s h0 hs1 (CN2_of_abs _ _ (strip2 s.re |s.im| h1 hs (abs_nonneg _) h3))
  · push_neg at hs
    apply zeta_ne_zero_parabola s (by linarith) h2
    have h5 : s.im^2 ≤ (27/50)^2 := by
      rw [← sq_abs s.im]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith

end EM

#print axioms EM.zeta_ne_zero_low2

namespace EM

noncomputable def emQ (x : ℝ) : ℝ := (x ^ 2 - x + 1 / 6) / 2

noncomputable def emR (a : ℝ) (s : ℂ) : ℂ :=
  emD a s - ((((a:ℝ):ℂ) ^ (-s) - (((a + 1 : ℝ)) : ℂ) ^ (-s)) / 2)
    - s / 12 * ((((a + 1 : ℝ)) : ℂ) ^ (-s - 1) - ((a:ℝ):ℂ) ^ (-s - 1))

theorem emR_integral (a : ℝ) (ha : 0 < a) (s : ℂ) (hs : s ≠ 1) :
    emR a s = s * (s + 1) * ∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set G : ℝ → ℂ := fun u => (u : ℂ) ^ (1 - s) / (1 - s) - (((u - a : ℝ)) : ℂ) * (u : ℂ) ^ (-s)
      - s * ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) + (u : ℂ) ^ (-s) / 2 with hG
  have hF : ∀ x ∈ Set.uIcc a (a+1),
      HasDerivAt G (s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hsl := Complex.ofReal_mem_slitPlane.2 hxp
    have d1 := (Complex.hasStrictDerivAt_cpow_const (c := -s) hsl).hasDerivAt.comp_ofReal
    have d2 := (Complex.hasStrictDerivAt_cpow_const (c := 1 - s) hsl).hasDerivAt.comp_ofReal
    have d3 := (Complex.hasStrictDerivAt_cpow_const (c := -s - 1) hsl).hasDerivAt.comp_ofReal
    have d0 : HasDerivAt (fun u : ℝ => (((u - a : ℝ)) : ℂ)) 1 x := by
      have := ((hasDerivAt_id x).sub_const a).ofReal_comp
      simpa using this
    have dq : HasDerivAt (fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ)) ((((x - a) - 1/2 : ℝ)) : ℂ) x := by
      have h : HasDerivAt (fun u : ℝ => emQ (u - a)) ((x - a) - 1/2) x := by
        have h0 := (((hasDerivAt_id x).sub_const a).pow 2).sub ((hasDerivAt_id x).sub_const a)
        have h1 := (h0.add_const (1/6)).div_const 2
        convert h1 using 1
        simp; ring
      exact h.ofReal_comp
    have := (((d2.div_const (1 - s)).sub (d0.mul d1)).sub ((dq.const_mul s).mul d3)).add (d1.div_const 2)
    convert this using 1
    have e1 : (1 - s - 1) = -s := by ring
    have e2 : (-s - 1 - 1) = -s - 2 := by ring
    simp only [e1, e2]
    rw [mul_div_cancel_left₀ _ h1s]
    push_cast
    ring
  have hcont : ContinuousOn
      (fun x : ℝ => s * (s + 1) * (((emQ (x - a) : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2))) (Set.uIcc a (a+1)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.mul
    · unfold emQ; fun_prop
    exact (Complex.hasStrictDerivAt_cpow_const (c := -s - 2) (Complex.ofReal_mem_slitPlane.2 hxp)).hasDerivAt.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hI
  rw [hI]
  simp only [hG, emR, emD, emQ]
  rw [show (s - 1) = -(1 - s) by ring]
  push_cast
  field_simp
  ring

theorem emR_bound_tele (a : ℝ) (ha : 0 < a) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖emR a s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
  rw [emR_integral a ha s hs, norm_mul, norm_mul]
  have hq : ∀ u ∈ Set.Icc a (a+1),
      ‖((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ ≤ (1/12) * u ^ (-(s.re + 2)) := by
    intro u hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hup, Complex.norm_real]
    have : (-s - 2).re = -(s.re + 2) := by simp; ring
    rw [this]
    have hp : 0 ≤ u ^ (-(s.re + 2)) := by positivity
    have hQ : ‖emQ (u - a)‖ ≤ 1/12 := by
      rw [Real.norm_eq_abs, abs_le]; unfold emQ
      constructor <;> nlinarith [sq_nonneg (u - a - 1/2), mul_nonneg (sub_nonneg.2 hu.1) (sub_nonneg.2 hu.2)]
    exact mul_le_mul_of_nonneg_right hQ hp
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
    (f := fun u : ℝ => ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2))
    (g := fun u : ℝ => (1/12) * u ^ (-(s.re + 2))) (a := a) (b := a + 1) (by linarith)
    (Filter.Eventually.of_forall (fun u hu => hq u ⟨hu.1.le, hu.2⟩)) ?_
  · have hI : ∫ u in a..(a+1), (1/12:ℝ) * u ^ (-(s.re + 2))
        = (1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
        rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1]⟩)]
      have : -(s.re + 2) + 1 = -(s.re + 1) := by ring
      rw [this]
      have : s.re + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [hI] at hle
    calc ‖s‖ * ‖s + 1‖ * ‖∫ u in a..(a+1), ((emQ (u - a) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖
        ≤ ‖s‖ * ‖s + 1‖ * ((1/12) * ((a ^ (-(s.re + 1)) - (a + 1) ^ (-(s.re + 1))) / (s.re + 1))) := by
          gcongr
      _ = _ := by ring
  · apply ContinuousOn.intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hup : 0 < u := lt_of_lt_of_le ha hu.1
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hup.ne'))).continuousWithinAt

open Filter Topology

theorem emR_shift_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) (k : ℕ) :
    ‖emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ / 12 / (s.re + 1) *
      (((N:ℝ) + k) ^ (-(s.re + 1)) - ((N:ℝ) + (k+1:ℕ)) ^ (-(s.re + 1))) := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := emR_bound_tele ((N:ℝ) + k) (by positivity) s hs0 hs
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [show (N:ℝ) + (k + 1) = (N:ℝ) + k + 1 by ring]
  ring

theorem emRTail_summable (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    Summable (fun k : ℕ => emR ((N:ℝ) + k) s) :=
  Summable.of_norm_bounded ((tele_real N hN (s.re + 1) (by linarith)).1.mul_left
    (‖s‖ * ‖s + 1‖ / 12 / (s.re + 1))) (emR_shift_bound N hN s hs0 hs)

/-- order-2 remainder tail bound. -/
theorem emRTail_bound (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    ‖∑' k : ℕ, emR ((N:ℝ) + k) s‖ ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  have ht := tele_real N hN (s.re + 1) (by linarith)
  refine (norm_tsum_le_tsum_norm (emRTail_summable N hN s hs0 hs).norm).trans ?_
  refine (Summable.tsum_le_tsum (emR_shift_bound N hN s hs0 hs) (emRTail_summable N hN s hs0 hs).norm
    (ht.1.mul_left _)).trans (le_of_eq ?_)
  rw [tsum_mul_left, ht.2, show -s.re - 1 = -(s.re + 1) by ring, mul_comm 12, ← div_div]
  ring

theorem emTail_split (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hs0 : 0 < s.re) (hs : s ≠ 1) :
    emTail N s = (N:ℂ) ^ (-s) / 2 - s / 12 * (N:ℂ) ^ (-s - 1) + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  set h : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s) with hh
  set h1 : ℕ → ℂ := fun k => ((((N:ℝ) + k : ℝ)) : ℂ) ^ (-s - 1) with hh1
  set f : ℕ → ℂ := fun k => h k / 2 - s / 12 * h1 k with hf
  have hA : ∀ k : ℕ, emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s = f k - f (k+1) := by
    intro k
    simp only [emR, hf, hh, hh1]
    push_cast
    ring_nf
  have hS : Summable (fun k => f k - f (k+1)) :=
    ((emTail_summable N hN s hs0 hs).sub (emRTail_summable N hN s hs0 hs)).congr hA
  have hnorm : ∀ (c : ℂ) (σ : ℝ), c.re = -σ → ∀ k : ℕ,
      ‖((((N:ℝ) + k : ℝ)) : ℂ) ^ c‖ = ((N:ℝ) + k) ^ (-σ) := by
    intro c σ hc k
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), hc]
  have t1 : Tendsto h atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh, hnorm (-s) s.re (by rw [Complex.neg_re])]
    exact rpow_tend_zero N hN s.re hs0
  have t2 : Tendsto h1 atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hh1, hnorm (-s - 1) (s.re + 1) (by rw [Complex.sub_re, Complex.neg_re, Complex.one_re]; ring)]
    exact rpow_tend_zero N hN (s.re + 1) (by linarith)
  have tf : Tendsto f atTop (𝓝 0) := by
    have := (t1.div_const 2).sub (t2.const_mul (s / 12))
    simpa [hf] using this
  have hT := tele_tsum f 0 hS tf
  have hsplit : emTail N s = (∑' k : ℕ, (emD ((N:ℝ) + k) s - emR ((N:ℝ) + k) s))
      + ∑' k : ℕ, emR ((N:ℝ) + k) s := by
    unfold emTail
    rw [(emTail_summable N hN s hs0 hs).tsum_sub (emRTail_summable N hN s hs0 hs)]
    ring
  rw [hsplit, tsum_congr hA, hT]
  simp only [hf, hh, hh1, Nat.cast_zero, add_zero, sub_zero, Complex.ofReal_natCast]

/-- ORDER-2 EULER-MACLAURIN for zeta on Re s > 0, s ≠ 1. -/
theorem zeta_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s - (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12)‖
      ≤ ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) := by
  rw [zeta_euler_maclaurin N hN s h0 h1]
  have := emTail_split N hN s h0 h1
  unfold emTail at this
  rw [this]
  have e : ∀ (x y z w r : ℂ), x + y - (z / 2 - s / 12 * w + r) - (x + y - z / 2 + s * w / 12) = -r := by
    intros; ring
  rw [e, norm_neg]
  exact emRTail_bound N hN s h0 h1

end EM

#print axioms EM.zeta_em2

namespace EM

theorem zeta_ne_zero_of_em2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hB : ‖s‖ * ‖s + 1‖ * (N:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have h := zeta_em2 N hN s h0 h1
  rw [hz, zero_sub, norm_neg] at h
  linarith

end EM


namespace EM
namespace RB2_T0

theorem nb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : z.re * z.re + z.im * z.im ≤ c ^ 2) : ‖z‖ ≤ c := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem nlb (z : ℂ) (c : ℝ) (hc : 0 ≤ c) (h : c ^ 2 ≤ z.re * z.re + z.im * z.im) : c ≤ ‖z‖ := by
  have e := Complex.sq_norm z
  rw [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem rp_half : (2:ℝ) ^ (-(1/2:ℝ)) ≤ 7072/10000 := by
  have hp : 0 < (2:ℝ) ^ (-(1/2:ℝ)) := by positivity
  have hx : ((2:ℝ) ^ (-(1/2:ℝ))) ^ 2 = 1/2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  nlinarith

theorem tile (s : ℂ) : 1/2 ≤ s.re → s.re ≤ 129/256 → 2 ≤ s.im → s.im ≤ 2 + 1/64 → riemannZeta s ≠ 0 := by
  intro h1 h2 h3 h4
  have h0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at h3; simp at h3; linarith
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  apply zeta_ne_zero_of_em2 2 (by norm_num) s h0 hs1
  simp only [Nat.cast_ofNat]
  -- algebra: B = 1 + w * g
  set w : ℂ := (2:ℂ) ^ (-s) with hw
  have e1 : (2:ℂ) ^ (1 - s) = 2 * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have e2 : (2:ℂ) ^ (-s - 1) = w / 2 := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_neg_one]; ring
  have e3 : 1 / (2:ℂ) ^ s = w := by rw [hw, Complex.cpow_neg, one_div]
  have hB : (∑ n ∈ Finset.range 2, 1 / ((n : ℂ) + 1) ^ s + (2 : ℂ) ^ (1 - s) / (s - 1)
        - (2:ℂ) ^ (-s) / 2 + s * (2:ℂ) ^ (-s - 1) / 12) = 1 + w * ((s + 3) / (2 * (s - 1)) + s / 24) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, e1, e2, ← hw]
    simp only [Nat.cast_zero, Nat.cast_one, zero_add, Complex.one_cpow, one_add_one_eq_two, e3]
    field_simp
    ring
  rw [hB]
  -- numeric have-chain
  have hn1 : ‖s‖ ≤ 208/100 := nb s _ (by norm_num) (by nlinarith)
  have hn2 : ‖s + 1‖ ≤ 252/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn3 : ‖s + 3‖ ≤ 405/100 := nb _ _ (by norm_num) (by simp; nlinarith)
  have hn4 : 206/100 ≤ ‖s - 1‖ := nlb _ _ (by norm_num) (by simp; nlinarith)
  have hpw : (2:ℝ) ^ (-s.re) ≤ 7072/10000 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) rp_half
  have hwn : ‖w‖ ≤ 7072/10000 := by
    rw [hw, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
    simpa using hpw
  have hR : (2:ℝ) ^ (-s.re - 1) ≤ 3536/10000 := by
    rw [show -s.re - 1 = -s.re + -1 by ring, Real.rpow_add (by norm_num), Real.rpow_neg_one]
    linarith
  have hg1 : ‖(s + 3) / (2 * (s - 1))‖ ≤ 405/412 := by
    simp only [norm_div, norm_mul, Complex.norm_ofNat]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hg2 : ‖s / 24‖ ≤ 208/2400 := by
    rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
  have hg : ‖(s + 3) / (2 * (s - 1)) + s / 24‖ ≤ 405/412 + 208/2400 :=
    le_trans (norm_add_le _ _) (by linarith)
  have hwg : ‖w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ ≤ 7072/10000 * (405/412 + 208/2400) := by
    rw [norm_mul]; exact mul_le_mul hwn hg (norm_nonneg _) (by norm_num)
  have hlo : 1 - 7072/10000 * (405/412 + 208/2400) ≤ ‖1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)‖ := by
    have := norm_sub_le (1 + w * ((s + 3) / (2 * (s - 1)) + s / 24)) (w * ((s + 3) / (2 * (s - 1)) + s / 24))
    simp only [add_sub_cancel_right, norm_one] at this
    linarith
  have hhi : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) / (12 * (s.re + 1)) ≤ 208/100 * (252/100) * (3536/10000) / 18 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have a : ‖s‖ * ‖s + 1‖ ≤ 208/100 * (252/100) := mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)
    have b : ‖s‖ * ‖s + 1‖ * (2:ℝ) ^ (-s.re - 1) ≤ 208/100 * (252/100) * (3536/10000) :=
      mul_le_mul a hR (by positivity) (by norm_num)
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg s) (norm_nonneg (s+1))) (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (-s.re - 1))]
  linarith

end RB2_T0
end EM

#print axioms EM.RB2_T0.tile

namespace EM

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t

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

/-! ## ORDER-2 DMSL machinery. Convention: (N:ℂ)^(-s) = ⟨rr N σ t, -ii N σ t⟩ (ncpow_eq). -/

noncomputable def PRe2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PRe N σ t - ((σ-1) * rr N σ t + t * ii N σ t) / 2
    + (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t) / (12 * (N:ℝ))
noncomputable def PIm2 (N : ℕ) (σ t : ℝ) : ℝ :=
  PIm N σ t - (t * rr N σ t - (σ-1) * ii N σ t) / 2
    + ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t) / (12 * (N:ℝ))

theorem bridge2 (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h1 : s ≠ 1) :
    (s - 1) * (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12) = ⟨PRe2 N s.re s.im, PIm2 N s.re s.im⟩ := by
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set w : ℂ := (N:ℂ)^(-s) with hwdef
  have e1 : (N : ℂ) ^ (1 - s) = N * w := by
    rw [show (1:ℂ) - s = 1 + -s by ring, Complex.cpow_add _ _ hNe, Complex.cpow_one]
  have e2 : (N : ℂ) ^ (-s - 1) = w / N := by
    rw [show -s - 1 = -s + -1 by ring, Complex.cpow_add _ _ hNe, Complex.cpow_neg_one]; ring
  have hX : (s - 1) * (S + (N : ℂ) ^ (1 - s) / (s - 1) - w / 2 + s * (N:ℂ) ^ (-s - 1) / 12)
      = (s-1) * S + N * w - ((s-1) * w) * (((1/2:ℝ)):ℂ) + ((s-1) * s * w) * (((1/(12*(N:ℝ)):ℝ)):ℂ) := by
    rw [e1, e2]; push_cast; field_simp; try ring
  rw [hX]
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw : w = ⟨rr N s.re s.im, -ii N s.re s.im⟩ := ncpow_eq N hN0 s
  rw [hw]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PRe2 PRe
    ring
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, hSre, hSim]
    unfold PIm2 PIm
    ring

end EM

#print axioms EM.bridge2

namespace EM

set_option maxHeartbeats 1000000 in
theorem crit2_of_bounds (N : ℕ) (σ t a b t1 q1 dR dI : ℝ) (hN : 1 ≤ N) (ha : 0 < a) (h1 : a ≤ σ)
    (h2 : σ ≤ b) (hb : b ≤ 1) (ht : 0 < t) (ht1 : t ≤ t1) (hq : (N:ℝ)^(-σ) ≤ q1)
    (hR : dR^2 ≤ PRe2 N σ t ^ 2) (hI : dI^2 ≤ PIm2 N σ t ^ 2)
    (hnum : (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2)
      < (12*(a+1))^2 * (dR^2 + dI^2)) :
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  set s : ℂ := (σ:ℂ) + (t:ℂ) * Complex.I with hsdef
  have hre : s.re = σ := by simp [hsdef]
  have him : s.im = t := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [him] at this; simp at this; linarith
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  apply zeta_ne_zero_of_em2 N hN s (by rw [hre]; linarith) hs1
  have hb2 := bridge2 N hN s hs1
  rw [hre, him] at hb2
  set B : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)
        - (N:ℂ) ^ (-s) / 2 + s * (N:ℂ) ^ (-s - 1) / 12 with hB
  have hP2 : (‖s - 1‖ * ‖B‖)^2 = PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2 := by
    rw [← norm_mul, hb2, Complex.sq_norm, Complex.normSq_apply]; ring
  have hs2 : ‖s‖^2 = σ^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hs3 : ‖s + 1‖^2 = (σ+1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hs4 : ‖s - 1‖^2 = (σ-1)^2 + t^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [hre, him]; ring
  have hu : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs1)
  rw [hre, Real.rpow_sub_one hN0.ne' (-σ)]
  set L : ℝ := ‖s‖ * ‖s + 1‖ * ((N:ℝ) ^ (-σ) / N) with hL
  rw [div_lt_iff₀ (by linarith)]
  have hpos : 0 ≤ ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (by linarith)) (norm_nonneg _)
  suffices hk : L * ‖s - 1‖ < ‖B‖ * (12 * (σ + 1)) * ‖s - 1‖ from lt_of_mul_lt_mul_right hk hu.le
  apply lt_of_pow_lt_pow_left₀ 2 hpos
  have hLs : (L * ‖s - 1‖)^2 = (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2 := by
    rw [hL, mul_pow, mul_pow, mul_pow, hs2, hs3, hs4]; ring
  have hRs : (‖B‖ * (12 * (σ + 1)) * ‖s - 1‖)^2 = (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) := by
    rw [← hP2]; ring
  rw [hLs, hRs]
  have hr0 : 0 ≤ (N:ℝ)^(-σ) / N := by positivity
  have hqq : ((N:ℝ)^(-σ) / N)^2 ≤ (q1/N)^2 :=
    pow_le_pow_left₀ hr0 (div_le_div_of_nonneg_right hq hN0.le) 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hσ3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht.le ht1 2
  have hs5 : (σ-1)^2 ≤ (1-a)^2 := by
    have e : (1-a)^2 - (σ-1)^2 = (σ-a)*(2-a-σ) := by ring
    have := mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)
    linarith
  have hA : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2)
      ≤ (b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2) :=
    mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
      (by linarith) (by positivity) (by positivity)
  have hLL : (σ^2 + t^2) * ((σ+1)^2 + t^2) * ((σ-1)^2 + t^2) * ((N:ℝ) ^ (-σ) / N)^2
      ≤ (q1/N)^2 * ((1-a)^2 + t1^2) * (b^2 + t1^2) * ((b+1)^2 + t1^2) := by
    calc _ ≤ ((b^2 + t1^2) * ((b+1)^2 + t1^2) * ((1-a)^2 + t1^2)) * (q1/N)^2 :=
          mul_le_mul hA hqq (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : (12*(a+1))^2 ≤ (12*(σ+1))^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hRR : (12*(a+1))^2 * (dR^2 + dI^2) ≤ (12*(σ+1))^2 * (PRe2 N σ t ^ 2 + PIm2 N σ t ^ 2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

end EM

#print axioms EM.crit2_of_bounds

namespace EM

/-! ## DMSL rh_boxes ORDER-2 interval machinery (oracle/dmsl/rh_boxes.py) -/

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

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem isq {x lo hi : ℝ} (h0 : 0 ≤ lo) (h : lo ≤ x ∧ x ≤ hi) : lo^2 ≤ x^2 ∧ x^2 ≤ hi^2 :=
  ⟨pow_le_pow_left₀ h0 h.1 2, pow_le_pow_left₀ (le_trans h0 h.1) h.2 2⟩

theorem ared (k : ℕ) (lo' hi' : ℝ) {x lo hi : ℝ} (hx : lo ≤ x ∧ x ≤ hi)
    (h : lo' ≤ lo - (k:ℝ) * (2 * 3.141593) ∧ hi - (k:ℝ) * (2 * 3.141592) ≤ hi') :
    lo' ≤ x - (k:ℝ) * (2 * Real.pi) ∧ x - (k:ℝ) * (2 * Real.pi) ≤ hi' := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m1 : (k:ℝ) * (2 * Real.pi) ≤ (k:ℝ) * (2 * 3.141593) := mul_le_mul_of_nonneg_left (by linarith) hk
  have m2 : (k:ℝ) * (2 * 3.141592) ≤ (k:ℝ) * (2 * Real.pi) := mul_le_mul_of_nonneg_left (by linarith) hk
  constructor <;> linarith [hx.1, hx.2, h.1, h.2]

theorem PRe2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PRe N σ t ∧ PRe N σ t ≤ b1)
    (hY : a2 ≤ (σ-1) * rr N σ t + t * ii N σ t ∧ (σ-1) * rr N σ t + t * ii N σ t ≤ b2)
    (hZ : a3 ≤ ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ∧
      ((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PRe2 N σ t ∧ PRe2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : (((σ-1)*σ - t^2) * rr N σ t + (t*(2*σ-1)) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PRe2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem PIm2_encl (N : ℕ) (hN : 1 ≤ N) {σ t lo hi a1 b1 a2 b2 a3 b3 : ℝ}
    (hP : a1 ≤ PIm N σ t ∧ PIm N σ t ≤ b1)
    (hY : a2 ≤ t * rr N σ t - (σ-1) * ii N σ t ∧ t * rr N σ t - (σ-1) * ii N σ t ≤ b2)
    (hZ : a3 ≤ (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ∧
      (t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t ≤ b3)
    (h : lo ≤ a1 - b2/2 + a3/(12*(N:ℝ)) ∧ b1 - a2/2 + b3/(12*(N:ℝ)) ≤ hi) :
    lo ≤ PIm2 N σ t ∧ PIm2 N σ t ≤ hi := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hc : (0:ℝ) < 12*(N:ℝ) := by linarith
  obtain ⟨z1, z2⟩ := hZ
  have w1 : a3/(12*(N:ℝ)) ≤ ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) := by
    gcongr
  have w2 : ((t*(2*σ-1)) * rr N σ t - ((σ-1)*σ - t^2) * ii N σ t)/(12*(N:ℝ)) ≤ b3/(12*(N:ℝ)) := by
    gcongr
  unfold PIm2
  constructor <;> linarith [hP.1, hP.2, hY.1, hY.2, h.1, h.2]

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

end EM



namespace EM
namespace RB2_G3s_c0

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((44210751/625000000) ≤ Real.cos (3/2) ∧ Real.cos (3/2) ≤ (707372017/10000000000)) ∧ ((4987474933/5000000000) ≤ Real.sin (3/2) ∧ Real.sin (3/2) ≤ (9974949867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp3 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp4 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt5 : ((-156101707/1000000000) ≤ Real.cos (1769/1024) ∧ Real.cos (1769/1024) ≤ (-1561017069/10000000000)) ∧ ((2469352467/2500000000) ≤ Real.sin (1769/1024) ∧ Real.sin (1769/1024) ≤ (9877409869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (2) ≤ t) (h4 : t ≤ (149/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2) ≤ t ∧ t ≤ (149/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (726803/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (846061/524288) := imul_nn (726803/524288) (846061/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3/2) (59629/524288) (by norm_num) hx2
  have hc2 : (-431686889/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (18418559/100000000) := cos_encl2 _ (3/2) (isub (-431686889/10000000000) (18418559/100000000) (imul_nn (351398497/5000000000) (707372017/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1134483883/10000000000) (1134483883/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (614373989/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2011080323/2000000000) := sin_encl2 _ (3/2) (iadd (614373989/625000000) (2011080323/2000000000) (imul_nn (2477608893/2500000000) (9974949867/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-20112937/2500000000) (20112937/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-305248799/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (81399319/625000000) := imul_px (-305248799/10000000000) (81399319/625000000) hp2 hc2 (by norm_num)
  have hi2 : (5844941993/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3555122173/5000000000) := imul_nn (5844941993/10000000000) (3555122173/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (9694751201/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (706399319/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5844941993/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3555122173/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-706399319/1250000000) (-12118439/50000000) hM hS2 (by norm_num)
  have e2 := imul_nn (5844941993/5000000000) (16553537619/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-305248799/5000000000) (81399319/312500000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (1357047959/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (16734628027/10000000000) := iadd (1357047959/2500000000) (16734628027/10000000000) (iadd (3019344717/5000000000) (14129849819/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9694751201/5000000000) (26313374633/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-3555122173/10000000000) (-730617749/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (5844941993/5000000000) (3555122173/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (828781151/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (908930641/500000000) := isub (828781151/1250000000) (908930641/500000000) (isub (208507379/100000000) (14934248403/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-81399319/1250000000) (381561/25000000) hM hr2 (by norm_num)
  have u2 := imul_nn (5844941993/5000000000) (16553537619/10000000000) hT hi2 (by norm_num)
  have hY := iadd (5519344717/5000000000) (16706162019/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-710657361/10000000000) (3032124633/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-3555122173/10000000000) (-730617749/5000000000) hM hi2 (by norm_num)
  have hYI := isub (750578137/10000000000) (3293623403/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-57951660157/10000000000) (-33/8) hm hsq (by norm_num)
  have hwi := imul_nn (0) (149/128) hT h2s (by norm_num)
  have g1 := imul_nx (-301902443/400000000) (1768967467/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (827676881/1000000000) hwi hi2 (by norm_num)
  have hZ := iadd (-301902443/400000000) (10045736277/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-355328681/10000000000) (1516062317/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-20602523199/5000000000) (-24110385721/10000000000) hw hi2 (by norm_num)
  have hZI := isub (296938213/125000000) (8544221743/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-1619685443/5000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (2326771131/2000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (540802481/1250000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (19583369949/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (540802481/1250000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (149/64) (5931643/8388608) (0) (540802481/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (2) ≤ t) (h4 : t ≤ (149/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (2) ≤ t ∧ t ≤ (149/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (726803/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (846061/524288) := imul_nn (726803/524288) (846061/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3/2) (59629/524288) (by norm_num) hx2
  have hc2 : (-431686889/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (18418559/100000000) := cos_encl2 _ (3/2) (isub (-431686889/10000000000) (18418559/100000000) (imul_nn (351398497/5000000000) (707372017/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1134483883/10000000000) (1134483883/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (614373989/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2011080323/2000000000) := sin_encl2 _ (3/2) (iadd (614373989/625000000) (2011080323/2000000000) (imul_nn (2477608893/2500000000) (9974949867/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-20112937/2500000000) (20112937/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-256682629/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (219034873/2000000000) := imul_px (-256682629/10000000000) (219034873/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (245749537/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (298948959/500000000) := imul_nn (245749537/500000000) (298948959/500000000) hp2 hs2 (by norm_num)
  have hS2 : (9743317371/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2219034873/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (245749537/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (298948959/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-346724199/1250000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (245749537/250000000) (1739976363/1250000000) hT hI2 (by norm_num)
  have e3 := icmul (-256682629/5000000000) (219034873/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (654282263/1000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (8055079817/5000000000) := iadd (654282263/1000000000) (8055079817/5000000000) (iadd (441011743/625000000) (1739976363/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9743317371/5000000000) (25830952819/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-298948959/2000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (245749537/250000000) (298948959/250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3764338191/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (8747858067/5000000000) := isub (3764338191/5000000000) (8747858067/5000000000) (isub (9743317371/5000000000) (13662848807/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-34224199/1250000000) (32085329/5000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (245749537/250000000) (1739976363/1250000000) hT hi2 (by norm_num)
  have hY := iadd (597261743/625000000) (6991990781/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-298794623/5000000000) (2549702819/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-298948959/2000000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-298794623/5000000000) (2022223807/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-56701660157/10000000000) (-4) hm hsq (by norm_num)
  have hwi := imul_nn (1) (149/64) hT h2s (by norm_num)
  have g1 := imul_nx (-3104910233/5000000000) (9096457/62500000) hw hr2 (by norm_num)
  have g2 := imul_nn (245749537/500000000) (1739976363/1250000000) hwi hi2 (by norm_num)
  have hZ := iadd (-647414863/5000000000) (1921905503/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-298794623/5000000000) (2549702819/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-8475451139/2500000000) (-245749537/125000000) hw hi2 (by norm_num)
  have hZI := isub (9531186857/5000000000) (291612059/80000000) g3 g4 (by norm_num)
  have hPR2 : (-50311939/1000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (5986350429/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3150359073/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (3862664713/2000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (3150359073/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (149/64) (9975795/16777216) (0) (3150359073/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (149/64) ≤ t) (h4 : t ≤ (85/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (149/64) ≤ t ∧ t ≤ (85/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1692121/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1930791/1048576) := imul_nn (1692121/1048576) (1930791/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1769/1024) (119335/1048576) (by norm_num) hx2
  have hc2 : (-537026547/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-10669807/250000000) := cos_encl2 _ (1769/1024) (isub (-537026547/2000000000) (-10669807/250000000) (imul_py (-156101707/1000000000) (-310181589/2000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-224823133/2000000000) (224823133/2000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (9635789667/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10055064109/10000000000) := sin_encl2 _ (1769/1024) (iadd (9635789667/10000000000) (10055064109/10000000000) (imul_nn (9813443907/10000000000) (9877409869/10000000000) pt5.2 hd2.1 (by norm_num)) (imul_nx (-1110339/62500000) (1110339/62500000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1898676013/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-253772149/10000000000) := imul_px (-1898676013/10000000000) (-253772149/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5729473483/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3555002847/5000000000) := imul_nn (5729473483/10000000000) (3555002847/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (8101323987/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9746227851/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5729473483/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3555002847/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2436556963/5000000000) (-506332749/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (3334732613/2500000000) (151087621/80000000) hT hI2 (by norm_num)
  have e3 := icmul (-1898676013/5000000000) (-253772149/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (9336929/20000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (16353077331/10000000000) := iadd (9336929/20000000) (16353077331/10000000000) (iadd (4232908263/5000000000) (16860621629/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18860894907/10000000000) (2588841773/1000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-3555002847/10000000000) (-143236837/1000000000) hM hI2 (by norm_num)
  have f3 := icmul (5729473483/5000000000) (3555002847/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (6073251889/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (17984473611/10000000000) := isub (6073251889/10000000000) (17984473611/10000000000) (isub (20293263277/10000000000) (29443420577/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (63443037/10000000000) (949338007/10000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (3334732613/2500000000) (151087621/80000000) hT hi2 (by norm_num)
  have hY := iadd (13402373489/10000000000) (2479411329/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-63041977/125000000) (-147703321/2500000000) hT hr2 (by norm_num)
  have v2 := imul_py (-3555002847/10000000000) (-143236837/1000000000) hM hi2 (by norm_num)
  have hYI := isub (-361098979/1000000000) (2964189563/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-7609/1024) (-13862915039/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (85/64) hT h2s (by norm_num)
  have g1 := imul_nx (175901087/1250000000) (14108423617/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (9442976313/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (175901087/1250000000) (2355139993/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-63041977/250000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-10566412759/2000000000) (-6354176329/2000000000) hw hi2 (by norm_num)
  have hZI := isub (5849840513/2000000000) (10566412759/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-5190547121/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (5316599459/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (145246847/250000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (10995652249/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (145246847/250000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (85/32) (5931643/8388608) (0) (145246847/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (149/64) ≤ t) (h4 : t ≤ (85/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (149/64) ≤ t ∧ t ≤ (85/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (1692121/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1930791/1048576) := imul_nn (1692121/1048576) (1930791/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1769/1024) (119335/1048576) (by norm_num) hx2
  have hc2 : (-537026547/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-10669807/250000000) := cos_encl2 _ (1769/1024) (isub (-537026547/2000000000) (-10669807/250000000) (imul_py (-156101707/1000000000) (-310181589/2000000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-224823133/2000000000) (224823133/2000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (9635789667/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (10055064109/10000000000) := sin_encl2 _ (1769/1024) (iadd (9635789667/10000000000) (10055064109/10000000000) (imul_nn (9813443907/10000000000) (9877409869/10000000000) pt5.2 hd2.1 (by norm_num)) (imul_nx (-1110339/62500000) (1110339/62500000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-798294953/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-213396089/10000000000) := imul_px (-798294953/5000000000) (-213396089/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (1204473421/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2989389249/5000000000) := imul_nn (1204473421/2500000000) (2989389249/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4201705047/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9786603911/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1204473421/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2989389249/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1223325489/5000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (11216658733/10000000000) (7940565193/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-798294953/2500000000) (-213396089/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (5576827943/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (482948069/312500000) := iadd (5576827943/10000000000) (482948069/312500000) (iadd (1754001551/2000000000) (7940565193/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (156513513/80000000) (25995666639/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-11957557/80000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (1204473421/1250000000) (2989389249/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (7606632129/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (2231821737/1250000000) := isub (7606632129/10000000000) (2231821737/1250000000) (isub (156513513/80000000) (1718147579/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (399147477/10000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (11216658733/10000000000) (7940565193/5000000000) hT hi2 (by norm_num)
  have hY := iadd (11216658733/10000000000) (16280277863/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2120470969/5000000000) (-496812769/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-11957557/80000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-2120470969/5000000000) (974494/9765625) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-7481/1024) (-13550415039/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (149/128) (85/32) hT h2s (by norm_num)
  have g1 := imul_nx (1156642229/10000000000) (11664149499/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (2804164683/5000000000) (7940565193/5000000000) hwi hi2 (by norm_num)
  have hZ := iadd (1352994319/2000000000) (5509055977/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2120470969/5000000000) (-15525399/625000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-43678947211/10000000000) (-6528445903/2500000000) hw hi2 (by norm_num)
  have hZI := isub (10936420837/5000000000) (43430540827/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-2281437173/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (5496864419/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2004764901/2500000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (21784650733/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (2004764901/2500000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (85/32) (9975795/16777216) (0) (2004764901/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c0
end EM



namespace EM
namespace RB2_G3s_c1

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-3748934117/10000000000) ≤ Real.cos (1001/512) ∧ Real.cos (1001/512) ≤ (-937233529/2500000000)) ∧ ((1158834901/1250000000) ≤ Real.sin (1001/512) ∧ Real.sin (1001/512) ≤ (9270679209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp3 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp4 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt5 : ((-5739591973/10000000000) ≤ Real.cos (4469/2048) ∧ Real.cos (4469/2048) ≤ (-1434897993/2500000000)) ∧ ((8188838989/10000000000) ≤ Real.sin (4469/2048) ∧ Real.sin (4469/2048) ≤ (818883899/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (85/32) ≤ t) (h4 : t ≤ (191/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85/32) ≤ t ∧ t ≤ (191/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (120663/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (135593/65536) := imul_nn (120663/65536) (135593/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1001/512) (7465/65536) (by norm_num) hx2
  have hc2 : (-60061601/125000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-333577421/1250000000) := cos_encl2 _ (1001/512) (isub (-60061601/125000000) (-333577421/1250000000) (imul_py (-3748934117/10000000000) (-3724613331/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1055993963/10000000000) (1055993963/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4391753707/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2424427131/2500000000) := sin_encl2 _ (1001/512) (iadd (4391753707/5000000000) (2424427131/2500000000) (imul_nn (9210536729/10000000000) (9270679209/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-85405863/2000000000) (85405863/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-339759803/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1586770201/10000000000) := imul_px (-339759803/1000000000) (-1586770201/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (5222703541/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6857317077/10000000000) := imul_nn (5222703541/10000000000) (6857317077/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (660240197/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8413229799/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (5222703541/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6857317077/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-42066149/100000000) (-412650123/2500000000) hM hS2 (by norm_num)
  have e2 := imul_nn (346820157/250000000) (5116201413/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (-339759803/500000000) (-1586770201/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (71774883/250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (7820332379/5000000000) := iadd (71774883/250000000) (7820332379/5000000000) (iadd (483309569/500000000) (470355129/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2192203779/1250000000) (12554116341/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-3428658539/10000000000) (-261135177/2000000000) hM hI2 (by norm_num)
  have f3 := icmul (5222703541/5000000000) (6857317077/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (5128671963/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (18091484139/10000000000) := isub (5128671963/10000000000) (18091484139/10000000000) (isub (18843306117/10000000000) (28536891221/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (7933851/200000000) (339759803/2000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (346820157/250000000) (5116201413/2500000000) hT hi2 (by norm_num)
  have hY := iadd (1426949883/1000000000) (22163604667/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10139706621/10000000000) (-2107429173/5000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-3428658539/10000000000) (-261135177/2000000000) hM hi2 (by norm_num)
  have hYI := isub (-552126921/625000000) (-786199807/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-92814941407/10000000000) (-7353/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (191/128) hT h2s (by norm_num)
  have g1 := imul_nx (11394063757/10000000000) (985462069/312500000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (5116201413/5000000000) hwi hi2 (by norm_num)
  have hZ := iadd (11394063757/10000000000) (20883594517/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5069853311/10000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-3977884267/625000000) (-300019837/80000000) hw hi2 (by norm_num)
  have hZI := isub (16216313157/5000000000) (3977884267/625000000) g3 g4 (by norm_num)
  have hPR2 : (-3868027179/5000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (10246214887/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1374626259/2000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (1572526397/625000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (1374626259/2000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (191/64) (5931643/8388608) (0) (1374626259/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (85/32) ≤ t) (h4 : t ≤ (191/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (85/32) ≤ t ∧ t ≤ (191/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (120663/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (135593/65536) := imul_nn (120663/65536) (135593/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1001/512) (7465/65536) (by norm_num) hx2
  have hc2 : (-60061601/125000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-333577421/1250000000) := cos_encl2 _ (1001/512) (isub (-60061601/125000000) (-333577421/1250000000) (imul_py (-3748934117/10000000000) (-3724613331/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1055993963/10000000000) (1055993963/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4391753707/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2424427131/2500000000) := sin_encl2 _ (1001/512) (iadd (4391753707/5000000000) (2424427131/2500000000) (imul_nn (9210536729/10000000000) (9270679209/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-85405863/2000000000) (85405863/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1428514049/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-266861873/2000000000) := imul_px (-1428514049/5000000000) (-266861873/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4391752659/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2883146769/5000000000) := imul_nn (4391752659/10000000000) (2883146769/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3571485951/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1733138127/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4391752659/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2883146769/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2166422659/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (11665593/10000000) (8604391139/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1428514049/2500000000) (-266861873/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (757022829/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (3635040887/2500000000) := iadd (757022829/2000000000) (3635040887/2500000000) (iadd (9499170341/10000000000) (8604391139/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9486759557/5000000000) (25861670489/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-288314677/2000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (4391752659/5000000000) (2883146769/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3720466019/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (4629934639/2500000000) := isub (3720466019/5000000000) (4629934639/2500000000) (isub (9486759557/5000000000) (13651621937/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (28570281/400000000) hM hr2 (by norm_num)
  have u2 := imul_nn (11665593/10000000) (8604391139/5000000000) hT hi2 (by norm_num)
  have hY := iadd (11665593/10000000) (17923039303/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-852644323/1000000000) (-14177037/40000000) hT hr2 (by norm_num)
  have v2 := imul_py (-288314677/2000000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-852644323/1000000000) (-420537173/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-91564941407/10000000000) (-7225/1024) hm hsq (by norm_num)
  have hwi := imul_nn (85/64) (191/64) hT h2s (by norm_num)
  have g1 := imul_nx (4707219317/5000000000) (327004513/125000000) hw hr2 (by norm_num)
  have g2 := imul_nn (11665593/20000000) (8604391139/5000000000) hwi hi2 (by norm_num)
  have hZ := iadd (7623617567/5000000000) (21684571659/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-852644323/1000000000) (-14177037/80000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-10559806599/2000000000) (-30986731407/10000000000) hw hi2 (by norm_num)
  have hZI := isub (22460288177/10000000000) (5102690337/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-1135276011/2500000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (10514414687/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (942812031/1000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (4981816229/2000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (942812031/1000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (191/64) (9975795/16777216) (0) (942812031/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (191/64) ≤ t) (h4 : t ≤ (53/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (191/64) ≤ t ∧ t ≤ (53/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (2168673/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2407583/1048576) := imul_nn (2168673/1048576) (2407583/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4469/2048) (119455/1048576) (by norm_num) hx2
  have hc2 : (-1334494811/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2384732793/5000000000) := cos_encl2 _ (4469/2048) (isub (-1334494811/2000000000) (-2384732793/5000000000) (imul_py (-5739591973/10000000000) (-1425586917/2500000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-466441041/5000000000) (466441041/5000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (299273619/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8842699997/10000000000) := sin_encl2 _ (4469/2048) (iadd (299273619/400000000) (8842699997/10000000000) (imul_nn (4067850741/5000000000) (818883899/1000000000) pt5.2 hd2.1 (by norm_num)) (imul_nx (-653861007/10000000000) (653861007/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1179538191/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-567188109/2000000000) := imul_px (-1179538191/2500000000) (-567188109/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (4448727929/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6252734607/10000000000) := imul_nn (4448727929/10000000000) (6252734607/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1320461809/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1432811891/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4448727929/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6252734607/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-111938429/312500000) (-1320461809/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (13276672413/10000000000) (10356091693/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1179538191/1250000000) (-567188109/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (258337157/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (13719840487/10000000000) := iadd (258337157/10000000000) (13719840487/10000000000) (iadd (1938928537/2000000000) (19391721577/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3940753211/2500000000) (4746189389/2000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-390795913/1250000000) (-556090991/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (4448727929/5000000000) (6252734607/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1092431403/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (17959858391/10000000000) := isub (1092431403/2500000000) (17959858391/10000000000) (isub (8437597413/5000000000) (26857314249/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (44311571/625000000) (1179538191/5000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (13276672413/10000000000) (10356091693/5000000000) hT hi2 (by norm_num)
  have hY := iadd (13985657549/10000000000) (2883907471/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15628881031/10000000000) (-8463510063/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-390795913/1250000000) (-556090991/5000000000) hM hi2 (by norm_num)
  have hYI := isub (-14516699049/10000000000) (-5337142759/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2905/256) (-45157470703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (53/32) hT h2s (by norm_num)
  have g1 := imul_nx (5122556083/2000000000) (53539975701/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (10356091693/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (5122556083/2000000000) (31948033697/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1953610129/2500000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-70953882943/10000000000) (-40178660223/10000000000) hw hi2 (by norm_num)
  have hZI := isub (32364219707/10000000000) (70953882943/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1276261693/1250000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (1877869571/2000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1677361229/2000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (14087309853/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (1677361229/2000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (53/16) (5931643/8388608) (0) (1677361229/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (191/64) ≤ t) (h4 : t ≤ (53/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (191/64) ≤ t ∧ t ≤ (53/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp3 rp4 h1 h2
  have hx2 : (2168673/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2407583/1048576) := imul_nn (2168673/1048576) (2407583/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4469/2048) (119455/1048576) (by norm_num) hx2
  have hc2 : (-1334494811/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2384732793/5000000000) := cos_encl2 _ (4469/2048) (isub (-1334494811/2000000000) (-2384732793/5000000000) (imul_py (-5739591973/10000000000) (-1425586917/2500000000) pt5.1 hd2.1 (by norm_num)) (imul_px (-466441041/5000000000) (466441041/5000000000) pt5.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (299273619/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (8842699997/10000000000) := sin_encl2 _ (4469/2048) (iadd (299273619/400000000) (8842699997/10000000000) (imul_nn (4067850741/5000000000) (818883899/1000000000) pt5.2 hd2.1 (by norm_num)) (imul_nx (-653861007/10000000000) (653861007/10000000000) pt5.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3967477877/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-37261441/156250000) := imul_px (-3967477877/10000000000) (-37261441/156250000) hp2 hc2 (by norm_num)
  have hi2 : (748183869/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (525790229/1000000000) := imul_nn (748183869/2000000000) (525790229/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (6032522123/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (118988559/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (748183869/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (525790229/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-118988559/625000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (1116430617/1000000000) (2177100167/1250000000) hT hI2 (by norm_num)
  have e3 := icmul (-3967477877/5000000000) (-37261441/78125000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (41422921/312500000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1580917111/1250000000) := iadd (41422921/312500000) (1580917111/1250000000) (iadd (4630244613/5000000000) (2177100167/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1800330821/1000000000) (6306393627/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1314475573/10000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (748183869/1000000000) (525790229/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (748750363/1000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (19058211391/10000000000) := isub (748750363/1000000000) (19058211391/10000000000) (isub (1800330821/1000000000) (26540050081/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (99186947/1000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (1116430617/1000000000) (2177100167/1250000000) hT hi2 (by norm_num)
  have hY := iadd (1116430617/1000000000) (9204335403/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3285567617/2500000000) (-7116935231/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-1314475573/10000000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-3285567617/2500000000) (-2901229829/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-2873/256) (-44532470703/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (191/128) (53/16) hT h2s (by norm_num)
  have g1 := imul_nx (21239603579/10000000000) (22262820197/5000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (1116430617/2000000000) (2177100167/1250000000) hwi hi2 (by norm_num)
  have hZ := iadd (3352719583/1250000000) (6194244173/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3285567617/2500000000) (-711693523/2000000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-59007629997/10000000000) (-16659238113/5000000000) hw hi2 (by norm_num)
  have hZI := isub (10088102879/5000000000) (27724581191/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-6761228737/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (2411529719/2500000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5614704349/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (27939728391/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (5614704349/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (53/16) (9975795/16777216) (0) (5614704349/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c1
end EM



namespace EM
namespace RB2_G3s_c2

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-3524318639/5000000000) ≤ Real.cos (4819/2048) ∧ Real.cos (4819/2048) ≤ (-7048637277/10000000000)) ∧ ((7093427417/10000000000) ≤ Real.sin (4819/2048) ∧ Real.sin (4819/2048) ≤ (3546713709/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-7808345523/10000000000) ≤ Real.cos (1263/512) ∧ Real.cos (1263/512) ≤ (-3904172761/5000000000)) ∧ ((3123689333/5000000000) ≤ Real.sin (1263/512) ∧ Real.sin (1263/512) ≤ (6247378667/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt4 : ((-7438895091/10000000000) ≤ Real.cos (4935/2048) ∧ Real.cos (4935/2048) ≤ (-743889509/1000000000)) ∧ ((835378281/1250000000) ≤ Real.sin (4935/2048) ∧ Real.sin (4935/2048) ≤ (6683026249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp5 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp6 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt7 : ((-4233547683/5000000000) ≤ Real.cos (5285/2048) ∧ Real.cos (5285/2048) ≤ (-1693419073/2000000000)) ∧ ((5320554113/10000000000) ≤ Real.sin (5285/2048) ∧ Real.sin (5285/2048) ≤ (2660277057/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (53/16) ≤ t) (h4 : t ≤ (445/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (53/16) ≤ t ∧ t ≤ (445/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1203791/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1263537/524288) := imul_nn (1203791/524288) (1263537/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4819/2048) (29873/524288) (by norm_num) hx2
  have hc2 : (-7452808187/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6633024603/10000000000) := cos_encl2 _ (4819/2048) (isub (-7452808187/10000000000) (-6633024603/10000000000) (imul_py (-3524318639/5000000000) (-879649439/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-404170909/10000000000) (404170909/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (66802941/100000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (936880783/1250000000) := sin_encl2 _ (4819/2048) (iadd (66802941/100000000) (936880783/1250000000) (imul_nn (3540956473/5000000000) (3546713709/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-200809423/5000000000) (200809423/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5269932451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3944019109/10000000000) := imul_px (-5269932451/10000000000) (-3944019109/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (3972125713/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5299799289/10000000000) := imul_nn (3972125713/10000000000) (5299799289/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4730067549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6055980891/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3972125713/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5299799289/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1513995223/5000000000) (-1182516887/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (1644708303/1250000000) (9212541733/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-5269932451/5000000000) (-3944019109/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-102547231/2500000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9354528361/10000000000) := iadd (-102547231/2500000000) (9354528361/10000000000) (iadd (5064837989/5000000000) (17242566579/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3917087189/2500000000) (21053996067/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-529979929/2000000000) (-248257857/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (3972125713/5000000000) (5299799289/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3030890803/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7879822143/5000000000) := isub (3030890803/5000000000) (7879822143/5000000000) (isub (2082672523/1250000000) (740746741/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (986004777/10000000000) (1317483113/5000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (1644708303/1250000000) (9212541733/5000000000) hT hi2 (by norm_num)
  have hY := iadd (14143671201/10000000000) (5265012423/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18321249537/10000000000) (-6532281649/5000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-529979929/2000000000) (-248257857/2500000000) hM hi2 (by norm_num)
  have hYI := isub (-17328218109/10000000000) (-10414663653/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-24922973633/2000000000) (-2841/256) hm hsq (by norm_num)
  have hwi := imul_nn (0) (445/256) hT h2s (by norm_num)
  have g1 := imul_nx (8753873663/2000000000) (32835596881/5000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (9212541733/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (8753873663/2000000000) (14976747099/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9160624769/10000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-6604337897/1000000000) (-2755080359/625000000) hw hi2 (by norm_num)
  have hZI := isub (1396826439/400000000) (6604337897/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-9116490091/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (5402848407/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3181035243/2500000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (27175560799/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (3181035243/2500000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (445/128) (5931643/8388608) (0) (3181035243/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (445/128) ≤ t) (h4 : t ≤ (233/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (445/128) ≤ t ∧ t ≤ (233/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1263413/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1323211/524288) := imul_nn (1263413/524288) (1323211/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1263/512) (29899/524288) (by norm_num) hx2
  have hc2 : (-8164619889/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1487874823/2000000000) := cos_encl2 _ (1263/512) (isub (-8164619889/10000000000) (-1487874823/2000000000) (imul_py (-7808345523/10000000000) (-7795648481/10000000000) pt3.1 hd2.1 (by norm_num)) (imul_px (-178137183/5000000000) (178137183/5000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (5791926993/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1338534313/2000000000) := sin_encl2 _ (1263/512) (iadd (5791926993/10000000000) (1338534313/2000000000) (imul_nn (6237219891/10000000000) (6247378667/10000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-222646449/5000000000) (222646449/5000000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5773259451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2211738643/5000000000) := imul_px (-5773259451/10000000000) (-2211738643/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (1721949797/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1183108641/2500000000) := imul_nn (1721949797/5000000000) (1183108641/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4226740549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2788261357/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1721949797/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1183108641/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2788261357/10000000000) (-1056685137/10000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (5986466091/5000000000) (3445803917/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (-5773259451/5000000000) (-2211738643/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-2361848077/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1831344969/2500000000) := iadd (-2361848077/10000000000) (1831344969/2500000000) (iadd (367386833/400000000) (1010770903/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14694527689/10000000000) (10151014003/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1183108641/5000000000) (-430487449/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (1721949797/2500000000) (1183108641/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (6090633459/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (157804461/100000000) := isub (6090633459/10000000000) (157804461/100000000) (isub (15555502587/10000000000) (2833530661/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1105869321/10000000000) (1443314863/5000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (5986466091/5000000000) (3445803917/2000000000) hT hi2 (by norm_num)
  have hY := iadd (13078801503/10000000000) (20115649311/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21018272689/10000000000) (-3844623813/2500000000) hT hr2 (by norm_num)
  have v2 := imul_py (-1183108641/5000000000) (-430487449/5000000000) hM hi2 (by norm_num)
  have hYI := isub (-20157297791/10000000000) (-1301227797/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-136291503907/10000000000) (-30528717041/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (233/128) hT h2s (by norm_num)
  have g1 := imul_nx (84401929/15625000) (78684621303/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (8614509793/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (84401929/15625000) (10912391387/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2101827269/2000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-64499062387/10000000000) (-42055134489/10000000000) hw hi2 (by norm_num)
  have hZI := isub (492906221/156250000) (64499062387/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-10168954627/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (4423442921/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13911189033/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (28546555929/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (13911189033/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (233/64) (5931643/8388608) (0) (13911189033/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (53/16) ≤ t) (h4 : t ≤ (233/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (53/16) ≤ t ∧ t ≤ (233/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp5 rp6 h1 h2
  have hx2 : (1203685/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1323035/524288) := imul_nn (1203685/524288) (1323035/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4935/2048) (59675/524288) (by norm_num) hx2
  have hc2 : (-409978201/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3315019937/5000000000) := cos_encl2 _ (4935/2048) (isub (-409978201/500000000) (-3315019937/5000000000) (imul_py (-7438895091/10000000000) (-7390708803/10000000000) pt4.1 hd2.1 (by norm_num)) (imul_px (-760668929/10000000000) (760668929/10000000000) pt4.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (362064593/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1882432237/2500000000) := sin_encl2 _ (4935/2048) (iadd (362064593/625000000) (1882432237/2500000000) (imul_nn (6639736187/10000000000) (6683026249/10000000000) pt4.2 hd2.1 (by norm_num)) (imul_nx (-846702699/10000000000) (846702699/10000000000) pt4.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-4875491247/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1657509573/5000000000) := imul_px (-4875491247/10000000000) (-1657509573/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (2896516053/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4477204823/10000000000) := imul_nn (2896516053/10000000000) (4477204823/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5124508753/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3342490427/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2896516053/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4477204823/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-835622607/5000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (383788377/400000000) (16299823809/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-4875491247/5000000000) (-1657509573/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-1827518283/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (9669785517/10000000000) := iadd (-1827518283/10000000000) (9669785517/10000000000) (iadd (7923464211/10000000000) (16299823809/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4243733811/2500000000) (12168754211/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-559650603/5000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (2896516053/5000000000) (4477204823/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (4010262799/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (9831888761/5000000000) := isub (4010262799/5000000000) (9831888761/5000000000) (isub (4243733811/2500000000) (6364202407/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (304718203/2500000000) hM hr2 (by norm_num)
  have u2 := imul_nn (383788377/400000000) (16299823809/10000000000) hT hi2 (by norm_num)
  have hY := iadd (383788377/400000000) (17518696621/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-8874917661/5000000000) (-10981000921/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-559650603/5000000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-8874917661/5000000000) (-1972339943/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-135041503907/10000000000) (-2809/256) hm hsq (by norm_num)
  have hwi := imul_nn (53/32) (233/64) hT h2s (by norm_num)
  have g1 := imul_nx (36374565551/10000000000) (65839367029/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (599669339/1250000000) (16299823809/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (41171920263/10000000000) (41069595419/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8874917661/5000000000) (-274525023/500000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-3023042363/500000000) (-7945618743/2500000000) hw hi2 (by norm_num)
  have hZI := isub (280652793/200000000) (137425867/25000000) g3 g4 (by norm_num)
  have hPR2 : (-8871369917/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (829489709/1000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13536068773/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (308291263/100000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (13536068773/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (233/64) (9975795/16777216) (0) (13536068773/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (233/64) ≤ t) (h4 : t ≤ (487/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (233/64) ≤ t ∧ t ≤ (487/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (2646069/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2765771/1048576) := imul_nn (2646069/1048576) (2765771/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5285/2048) (59851/1048576) (by norm_num) hx2
  have hc2 : (-4385391939/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8149614211/10000000000) := cos_encl2 _ (5285/2048) (isub (-4385391939/5000000000) (-8149614211/10000000000) (imul_py (-4233547683/5000000000) (-8453302723/10000000000) pt7.1 hd2.1 (by norm_num)) (imul_px (-4745133/156250000) (4745133/156250000) pt7.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (120714979/250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1160768409/2000000000) := sin_encl2 _ (5285/2048) (iadd (120714979/250000000) (1160768409/2000000000) (imul_nn (5311887091/10000000000) (2660277057/5000000000) pt7.2 hd2.1 (by norm_num)) (imul_nx (-483287931/10000000000) (483287931/10000000000) pt7.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-6201882219/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-193831539/400000000) := imul_px (-6201882219/10000000000) (-193831539/400000000) hp2 hc2 (by norm_num)
  have hi2 : (287110157/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (820787407/2000000000) := imul_nn (287110157/1000000000) (820787407/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3798117781/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (206168461/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (287110157/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (820787407/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2577105763/10000000000) (-189905889/2000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (10452604153/10000000000) (7807098969/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-6201882219/5000000000) (-193831539/200000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-70754157/156250000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (4973091543/10000000000) := iadd (-70754157/156250000) (4973091543/10000000000) (iadd (787549839/1000000000) (14664668493/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6913761273/5000000000) (9805082081/5000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-1025984259/5000000000) (-22430481/312500000) hM hI2 (by norm_num)
  have f3 := icmul (287110157/500000000) (820787407/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1584355967/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (795996477/500000000) := isub (1584355967/2500000000) (795996477/500000000) (isub (7272648969/5000000000) (541553317/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (605723559/5000000000) (310094111/1000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (10452604153/10000000000) (7807098969/5000000000) hT hi2 (by norm_num)
  have hY := iadd (11664051271/10000000000) (2339392381/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5899055939/2500000000) (-8820849333/5000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-1025984259/5000000000) (-22430481/312500000) hM hi2 (by norm_num)
  have hYI := isub (-5719612091/2500000000) (-3897432537/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-148506469727/10000000000) (-66895751953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (487/256) hT h2s (by norm_num)
  have g1 := imul_nx (2026016649/312500000) (92101963401/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (7807098969/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (2026016649/312500000) (9990906237/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5899055939/5000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-12189224021/2000000000) (-38412899691/10000000000) hw hi2 (by norm_num)
  have hZI := isub (26614787813/10000000000) (12189224021/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-279612001/250000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (3303943507/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7620619217/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (14949287697/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (7620619217/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (487/128) (5931643/8388608) (0) (7620619217/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c2
end EM



namespace EM
namespace RB2_G3s_c3

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4507128303/5000000000) ≤ Real.cos (5517/2048) ∧ Real.cos (5517/2048) ≤ (-1802851321/2000000000)) ∧ ((4329339193/10000000000) ≤ Real.sin (5517/2048) ∧ Real.sin (5517/2048) ≤ (2164669597/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4377357749/5000000000) ≤ Real.cos (5401/2048) ∧ Real.cos (5401/2048) ≤ (-8754715497/10000000000)) ∧ ((2416348307/5000000000) ≤ Real.sin (5401/2048) ∧ Real.sin (5401/2048) ≤ (966539323/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt7 : ((-427542139/2500000000) ≤ Real.cos (9299/2048) ∧ Real.cos (9299/2048) ≤ (-342033711/2000000000)) ∧ ((-1231585129/1250000000) ≤ Real.sin (9299/2048) ∧ Real.sin (9299/2048) ≤ (-9852681031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp8 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp9 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (487/128) ≤ t) (h4 : t ≤ (127/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (487/128) ≤ t ∧ t ≤ (127/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (2764851/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2884557/1048576) := imul_nn (2764851/1048576) (2884557/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5517/2048) (59853/1048576) (by norm_num) hx2
  have hc2 : (-2315344113/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4376225913/5000000000) := cos_encl2 _ (5517/2048) (isub (-2315344113/2500000000) (-4376225913/5000000000) (imul_py (-4507128303/5000000000) (-1124946459/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-123559923/5000000000) (123559923/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (475968771/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (968775077/2000000000) := sin_encl2 _ (5517/2048) (iadd (475968771/1250000000) (968775077/2000000000) (imul_nn (4322286359/10000000000) (2164669597/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-514536191/10000000000) (514536191/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-6548783637/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5204237783/10000000000) := imul_px (-6548783637/10000000000) (-5204237783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2264101269/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (171256897/500000000) := imul_nn (2264101269/10000000000) (171256897/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3451216363/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4795762217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2264101269/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (171256897/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2397881109/10000000000) (-86280409/1000000000) hM hS2 (by norm_num)
  have e2 := imul_nn (2153549449/2500000000) (67967581/50000000) hT hI2 (by norm_num)
  have e3 := icmul (-6548783637/5000000000) (-5204237783/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-6881250587/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (18142473/78125000) := iadd (-6881250587/10000000000) (18142473/78125000) (iadd (6216316687/10000000000) (1273071211/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3282699939/2500000000) (19033181299/10000000000) hT hS2 (by norm_num)
  have f2 := imul_py (-171256897/1000000000) (-566025317/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (2264101269/5000000000) (171256897/250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (6846549193/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (16217547731/10000000000) := isub (6846549193/10000000000) (16217547731/10000000000) (isub (13696825073/10000000000) (20745750269/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (260211889/2000000000) (3274391819/10000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (2153549449/2500000000) (67967581/50000000) hT hi2 (by norm_num)
  have hY := iadd (9915257241/10000000000) (16867908019/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1299524253/500000000) (-495012461/250000000) hT hr2 (by norm_num)
  have v2 := imul_py (-171256897/1000000000) (-566025317/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-25424459743/10000000000) (-1808792947/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-16513/1024) (-73003234863/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (127/64) hT h2s (by norm_num)
  have g1 := imul_nx (75985238631/10000000000) (26401382861/2500000000) hw hr2 (by norm_num)
  have g2 := imul_nn (0) (67967581/100000000) hwi hi2 (by norm_num)
  have hZ := iadd (75985238631/10000000000) (14050286193/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1299524253/1000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_py (-863026471/156250000) (-16528671669/5000000000) hw hi2 (by norm_num)
  have hZI := isub (2507762601/1250000000) (863026471/156250000) g3 g4 (by norm_num)
  have hPR2 : (-3037288247/2500000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (409607331/2000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3345286959/2000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (15615590763/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (3345286959/2000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (127/32) (5931643/8388608) (0) (3345286959/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (233/64) ≤ t) (h4 : t ≤ (127/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (233/64) ≤ t ∧ t ≤ (127/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (2646067/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2884557/1048576) := imul_nn (2646067/1048576) (2884557/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5401/2048) (119245/1048576) (by norm_num) hx2
  have hc2 : (-9304294077/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4074263497/5000000000) := cos_encl2 _ (5401/2048) (isub (-9304294077/10000000000) (-4074263497/5000000000) (imul_py (-4377357749/5000000000) (-8698105573/10000000000) pt3.1 hd2.1 (by norm_num)) (imul_px (-549578579/10000000000) (549578579/10000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (1902926629/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (5828290687/10000000000) := sin_encl2 _ (5401/2048) (iadd (1902926629/5000000000) (5828290687/10000000000) (imul_nn (480144733/1000000000) (966539323/2000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-124449259/1250000000) (124449259/1250000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2766183923/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-162970501/400000000) := imul_px (-2766183923/5000000000) (-162970501/400000000) hp2 hc2 (by norm_num)
  have hi2 : (76117047/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (3465523309/10000000000) := imul_nn (76117047/400000000) (3465523309/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2233816077/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (237029499/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (76117047/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (3465523309/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1481434369/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (1385568121/2000000000) (13753795633/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-2766183923/2500000000) (-162970501/200000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-351145591/625000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (5605270583/10000000000) := iadd (-351145591/625000000) (5605270583/10000000000) (iadd (1361601559/2500000000) (13753795633/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1626497331/1000000000) (5879442651/2500000000) hT hS2 (by norm_num)
  have f2 := imul_py (-216595207/2500000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (76117047/200000000) (3465523309/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (2333481673/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (10289149541/5000000000) := isub (2333481673/2500000000) (10289149541/5000000000) (isub (1626497331/1000000000) (3048018929/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (691545981/5000000000) hM hr2 (by norm_num)
  have u2 := imul_nn (1385568121/2000000000) (13753795633/10000000000) hT hi2 (by norm_num)
  have hY := iadd (1385568121/2000000000) (3027377519/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21956584889/10000000000) (-2966572401/2000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-216595207/2500000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-21956584889/10000000000) (-13966481177/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-16385/1024) (-66270751953/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (233/128) (127/32) hT h2s (by norm_num)
  have g1 := imul_nx (54000888237/10000000000) (88523288239/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (1731960151/5000000000) (13753795633/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (57464808539/10000000000) (3196158871/312500000) g1 g2 (by norm_num)
  have g3 := imul_px (-21956584889/10000000000) (-3708215501/5000000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-11090351449/2000000000) (-5044333941/2000000000) hw hi2 (by norm_num)
  have hZI := isub (204067801/625000000) (48035326243/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1349050779/1250000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (6402895443/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51416289/31250000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (16779031727/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (51416289/31250000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (127/32) (9975795/16777216) (0) (51416289/31250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (127/32) ≤ t) (h4 : t ≤ (275/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/32) ≤ t ∧ t ≤ (275/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (721139/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780813/262144) := imul_nn (721139/262144) (780813/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5867/2048) (29837/262144) (by norm_num) hx2
  have hc2 : (-4965157937/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4622909603/5000000000) := cos_encl2 _ (5867/2048) (isub (-4965157937/5000000000) (-4622909603/5000000000) (imul_py (-1923844259/2000000000) (-1911382757/2000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-311094579/10000000000) (311094579/10000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (324136181/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1914043907/5000000000) := sin_encl2 _ (5867/2048) (iadd (324136181/2000000000) (1914043907/5000000000) (imul_nn (2715532231/10000000000) (341654561/1250000000) pt6.2 hd2.1 (by norm_num)) (imul_nx (-547425663/5000000000) (547425663/5000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-140435907/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2748797857/5000000000) := imul_px (-140435907/200000000) (-2748797857/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (963662407/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (2706867491/10000000000) := imul_nn (963662407/10000000000) (2706867491/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (59564093/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2251202143/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (963662407/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (2706867491/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp8 rp9 h1 h2
  have hx3 : (2285957/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2475131/524288) := imul_nn (2285957/524288) (2475131/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (9299/2048) (94587/524288) (by norm_num) hx3
  have hc3 : (-435961817/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (95188629/10000000000) := cos_encl2 _ (9299/2048) (isub (-435961817/1250000000) (95188629/10000000000) (imul_py (-427542139/2500000000) (-1682337351/10000000000) pt7.1 hd3.1 (by norm_num)) (imul_nx (-88876299/500000000) (88876299/500000000) pt7.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-25403033/25000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9383806789/10000000000) := sin_encl2 _ (9299/2048) (iadd (-25403033/25000000) (-9383806789/10000000000) (imul_py (-1231585129/1250000000) (-9692338957/10000000000) pt7.2 hd3.1 (by norm_num)) (imul_nx (-38566521/1250000000) (38566521/1250000000) pt7.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-2013621967/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (54957197/10000000000) := imul_px (-2013621967/10000000000) (54957197/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-733322611/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-4116593449/10000000000) := imul_px (-733322611/1250000000) (-4116593449/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (964582683/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (4557361483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4902918481/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-704862979/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1139340371/5000000000) (-24114567/1000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-21067227849/10000000000) (-1118969979/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (-6040865901/10000000000) (164871591/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-7346693623/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-2835561987/5000000000) := iadd (-7346693623/2500000000) (-2835561987/5000000000) (iadd (-23345908591/10000000000) (-1167199113/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3828187523/10000000000) (19582412623/10000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (352431489/10000000000) (2451459241/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (-2199967833/1250000000) (-12349780347/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (13726508629/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (18414861899/5000000000) := isub (13726508629/10000000000) (18414861899/5000000000) (isub (688364141/5000000000) (9614990567/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-27478599/10000000000) (125851373/1250000000) hM hr3 (by norm_num)
  have u2 := imul_px (-12603982377/5000000000) (-65350921/40000000) hT hi3 (by norm_num)
  have hY := iadd (-25235443353/10000000000) (-7665459633/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-865228189/1000000000) (118072103/5000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (514574181/5000000000) (733322611/2500000000) hM hi3 (by norm_num)
  have hYI := isub (-5792786167/5000000000) (-198251039/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-188381347657/10000000000) (-16257/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (275/128) hT h2s (by norm_num)
  have g1 := imul_nx (-258822771/2500000000) (18966440991/5000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-12603982377/10000000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-13639273461/10000000000) (18966440991/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-865228189/2000000000) (118072103/10000000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (65354941113/10000000000) (110515441383/10000000000) hw hi3 (by norm_num)
  have hZI := isub (-14355197791/1250000000) (-6523686901/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-22100183567/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (800028887/1000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10932966753/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (8162074943/2000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (10932966753/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (275/64) (9686333/16777216) (0) (10932966753/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (127/32) ≤ t) (h4 : t ≤ (275/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (127/32) ≤ t ∧ t ≤ (275/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (721139/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (780813/262144) := imul_nn (721139/262144) (780813/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5867/2048) (29837/262144) (by norm_num) hx2
  have hc2 : (-4965157937/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4622909603/5000000000) := cos_encl2 _ (5867/2048) (isub (-4965157937/5000000000) (-4622909603/5000000000) (imul_py (-1923844259/2000000000) (-1911382757/2000000000) pt6.1 hd2.1 (by norm_num)) (imul_px (-311094579/10000000000) (311094579/10000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (324136181/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1914043907/5000000000) := sin_encl2 _ (5867/2048) (iadd (324136181/2000000000) (1914043907/5000000000) (imul_nn (2715532231/10000000000) (341654561/1250000000) pt6.2 hd2.1 (by norm_num)) (imul_nx (-547425663/5000000000) (547425663/5000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5904602733/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-9245817/20000000) := imul_px (-5904602733/10000000000) (-9245817/20000000) hp2 hc2 (by norm_num)
  have hi2 : (810340259/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (455239049/2000000000) := imul_nn (810340259/10000000000) (455239049/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4095397267/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (10754183/20000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (810340259/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (455239049/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-10754183/80000000) (0) hM hS2 (by norm_num)
  have e2 := imul_nn (1608018951/5000000000) (2445131611/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (-5904602733/5000000000) (-9245817/10000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-9937440439/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (133677361/2500000000) := iadd (-9937440439/10000000000) (133677361/2500000000) (iadd (1871765027/10000000000) (2445131611/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16253607903/10000000000) (577617251/250000000) hT hS2 (by norm_num)
  have f2 := imul_py (-142262203/2500000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (810340259/5000000000) (455239049/1000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (11701217413/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (11026529167/5000000000) := isub (11701217413/10000000000) (11026529167/5000000000) (isub (16253607903/10000000000) (5918434713/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (369037671/2500000000) hM hr2 (by norm_num)
  have u2 := imul_nn (1608018951/5000000000) (2445131611/2500000000) hT hi2 (by norm_num)
  have hY := iadd (1608018951/5000000000) (1407084641/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25371339869/10000000000) (-18347168109/10000000000) hT hr2 (by norm_num)
  have v2 := imul_py (-142262203/2500000000) (0) hM hi2 (by norm_num)
  have hYI := isub (-25371339869/10000000000) (-17778119297/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-187131347657/10000000000) (-16129/1024) hm hsq (by norm_num)
  have hwi := imul_nn (127/64) (275/64) hT h2s (by norm_num)
  have g1 := imul_nx (36407661717/5000000000) (110493626681/10000000000) hw hr2 (by norm_num)
  have g2 := imul_nn (1608018951/10000000000) (2445131611/2500000000) hwi hi2 (by norm_num)
  have hZ := iadd (14884668477/2000000000) (38487729/3200000) g1 g2 (by norm_num)
  have g3 := imul_px (-25371339869/10000000000) (-4586792027/5000000000) hwi hr2 (by norm_num)
  have g4 := imul_py (-42594748373/10000000000) (-12763650427/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-6303844721/5000000000) (33421164319/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-3116201601/2500000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (196905677/500000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20064956667/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (36131276783/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (20064956667/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (275/64) (9975795/16777216) (0) (20064956667/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c3
end EM



namespace EM
namespace RB2_G3s_c4

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9987846317/10000000000) ≤ Real.cos (6333/2048) ∧ Real.cos (6333/2048) ≤ (-2496961579/2500000000)) ∧ ((492875201/10000000000) ≤ Real.sin (6333/2048) ∧ Real.sin (6333/2048) ≤ (246437601/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((187375781/1000000000) ≤ Real.cos (10037/2048) ∧ Real.cos (10037/2048) ≤ (1873757811/10000000000)) ∧ ((-9822883063/10000000000) ≤ Real.sin (10037/2048) ∧ Real.sin (10037/2048) ≤ (-4911441531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp6 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp7 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt8 : ((-4963380153/5000000000) ≤ Real.cos (3341/1024) ∧ Real.cos (3341/1024) ≤ (-1985352061/2000000000)) ∧ ((-302017159/2500000000) ≤ Real.sin (3341/1024) ∧ Real.sin (3341/1024) ≤ (-241613727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt9 : ((-9725440931/10000000000) ≤ Real.cos (6915/2048) ∧ Real.cos (6915/2048) ≤ (-972544093/1000000000)) ∧ ((-581796717/2500000000) ≤ Real.sin (6915/2048) ∧ Real.sin (6915/2048) ≤ (-2327186867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (275/64) ≤ t) (h4 : t ≤ (37/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/64) ≤ t ∧ t ≤ (37/8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (3123043/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3361949/1048576) := imul_nn (3123043/1048576) (3361949/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (6333/2048) (119453/1048576) (by norm_num) hx2
  have hc2 : (-2008798859/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9866889213/10000000000) := cos_encl2 _ (6333/2048) (isub (-2008798859/2000000000) (-9866889213/10000000000) (imul_py (-9987846317/10000000000) (-9923037191/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28073989/5000000000) (28073989/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-64813101/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (326136649/2000000000) := sin_encl2 _ (6333/2048) (iadd (-64813101/1000000000) (326136649/2000000000) (imul_nn (489677033/10000000000) (246437601/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1137808043/10000000000) (1137808043/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-7102178151/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5866886063/10000000000) := imul_px (-7102178151/10000000000) (-5866886063/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-458297941/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1153067453/10000000000) := imul_px (-458297941/10000000000) (1153067453/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2897821849/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4133113937/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-458297941/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1153067453/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (4949907/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (5327981/1048576) := imul_nn (4949907/1048576) (5327981/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (10037/2048) (189037/1048576) (by norm_num) hx3
  have hc3 : (72441789/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (728924907/2000000000) := cos_encl2 _ (10037/2048) (isub (72441789/10000000000) (728924907/2000000000) (imul_nn (1843308513/10000000000) (1873757811/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-442716681/2500000000) (442716681/2500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-10160683619/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9325456817/10000000000) := sin_encl2 _ (10037/2048) (iadd (-10160683619/10000000000) (-9325456817/10000000000) (imul_py (-9822883063/10000000000) (-9663257373/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-84450139/2500000000) (84450139/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1271183/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2104225571/10000000000) := imul_nn (1271183/400000000) (2104225571/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1173255027/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-409099583/1000000000) := imul_px (-1173255027/2000000000) (-409099583/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (183100089/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1559334877/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1581143269/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2937928377/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1559334877/5000000000) (-183100089/2500000000) hM hS3 (by norm_num)
  have e2 := imul_px (-29251150477/10000000000) (-6311955497/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (3813549/400000000) (6312676713/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-16137240753/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-7043634637/10000000000) := iadd (-16137240753/5000000000) (-7043634637/10000000000) (iadd (-32369820231/10000000000) (-267126227/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6294065559/5000000000) (1153907809/400000000) hT hS3 (by norm_num)
  have f2 := imul_nx (367241047/5000000000) (1581143269/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (-3519765081/2000000000) (-1227298749/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2169883207/1000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (5714004817/1250000000) := isub (2169883207/1000000000) (5714004817/1250000000) (isub (471292229/500000000) (28113213131/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-526056393/5000000000) (-7944893/10000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-10852609/4000000) (-17578497707/10000000000) hT hi3 (by norm_num)
  have hY := iadd (-14091817643/5000000000) (-87932213/50000000) u1 u2 (by norm_num)
  have v1 := imul_nn (136552861/10000000000) (4866021633/5000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (1022748957/10000000000) (91660549/312500000) hM hi3 (by norm_num)
  have hYI := isub (-2796584707/10000000000) (8709294309/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1393/64) (-23235168457/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (37/16) hT h2s (by norm_num)
  have g1 := imul_py (-22899892347/5000000000) (-295361511/5000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-10852609/8000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-7420693243/1250000000) (-295361511/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (4866021633/10000000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (76043981813/10000000000) (3990098273/312500000) hw hi3 (by norm_num)
  have hZI := isub (-3990098273/312500000) (-3558898009/500000000) g3 g4 (by norm_num)
  have hPR2 : (-25130303149/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (3515887017/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6898715447/5000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (4513316533/1000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (6898715447/5000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (37/8) (9686333/16777216) (0) (6898715447/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (275/64) ≤ t) (h4 : t ≤ (37/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (275/64) ≤ t ∧ t ≤ (37/8) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp6 rp7 h1 h2
  have hx2 : (3123043/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3361949/1048576) := imul_nn (3123043/1048576) (3361949/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (6333/2048) (119453/1048576) (by norm_num) hx2
  have hc2 : (-2008798859/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9866889213/10000000000) := cos_encl2 _ (6333/2048) (isub (-2008798859/2000000000) (-9866889213/10000000000) (imul_py (-9987846317/10000000000) (-9923037191/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-28073989/5000000000) (28073989/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-64813101/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (326136649/2000000000) := sin_encl2 _ (6333/2048) (iadd (-64813101/1000000000) (326136649/2000000000) (imul_nn (489677033/10000000000) (246437601/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1137808043/10000000000) (1137808043/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1194439269/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-493344343/1000000000) := imul_px (-1194439269/2000000000) (-493344343/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-96345277/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (12120129/125000000) := imul_px (-96345277/2500000000) (12120129/125000000) hp2 hs2 (by norm_num)
  have hS2 : (805560731/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (506655657/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-96345277/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (12120129/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1266639143/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-14259101/80000000) (448444773/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1194439269/1000000000) (-493344343/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-7496709729/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-538243913/1000000000) := iadd (-7496709729/5000000000) (-538243913/1000000000) (iadd (-190564173/625000000) (448444773/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1730696883/1000000000) (23432824137/10000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (-12120129/500000000) (96345277/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-96345277/1250000000) (12120129/62500000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (15271402913/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (24445988933/10000000000) := isub (15271402913/10000000000) (24445988933/10000000000) (isub (17210623553/10000000000) (23675226717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (1493049087/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-14259101/80000000) (448444773/1000000000) hT hi2 (by norm_num)
  have hY := iadd (-14259101/80000000) (5977496817/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-863169003/312500000) (-10599194869/5000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (-12120129/500000000) (96345277/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-27717753373/10000000000) (-10477993579/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1385/64) (-23078918457/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (275/128) (37/8) hT h2s (by norm_num)
  have g1 := imul_nx (45543415453/5000000000) (129242061529/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-14259101/80000000) (448444773/1000000000) hwi hi2 (by norm_num)
  have hZ := iadd (89304443281/10000000000) (133726509259/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-863169003/312500000) (-10599194869/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (-5245743333/2500000000) (8339888041/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-35961296137/10000000000) (10383778463/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-14261149397/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (1080692569/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (189461009/78125000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (2421095191/625000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_zero
  have hdI : (189461009/78125000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (37/8) (9975795/16777216) (0) (189461009/78125000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (37/8) ≤ t) (h4 : t ≤ (613/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (37/8) ≤ t ∧ t ≤ (613/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1680765/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1740419/524288) := imul_nn (1680765/524288) (1740419/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3341/1024) (29827/524288) (by norm_num) hx2
  have hc2 : (-124943599/125000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920984287/5000000000) := cos_encl2 _ (3341/1024) (isub (-124943599/125000000) (-4920984287/5000000000) (imul_py (-4963380153/5000000000) (-2477674047/2500000000) pt8.1 hd2.1 (by norm_num)) (imul_nx (-34363807/5000000000) (34363807/5000000000) pt8.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-1772806871/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-320687713/5000000000) := sin_encl2 _ (3341/1024) (iadd (-1772806871/10000000000) (-320687713/5000000000) (imul_py (-302017159/2500000000) (-1206113661/10000000000) pt8.2 hd2.1 (by norm_num)) (imul_nx (-112947647/2000000000) (112947647/2000000000) pt8.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1766969739/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2926034083/5000000000) := imul_px (-1766969739/2500000000) (-2926034083/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-156695507/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-381364021/10000000000) := imul_px (-156695507/1250000000) (-381364021/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (733030261/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2073965917/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-156695507/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-381364021/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2073965917/10000000000) (-733030261/10000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-1500849153/2500000000) (-1763808597/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1766969739/1250000000) (-2926034083/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-22213120441/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-1420097519/1000000000) := iadd (-22213120441/10000000000) (-1420097519/1000000000) (iadd (-8077362529/10000000000) (-1248419429/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3390264957/2500000000) (19864704799/10000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (19068201/2000000000) (156695507/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (-156695507/625000000) (-381364021/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (6848502921/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (11138245953/5000000000) := isub (6848502921/5000000000) (11138245953/5000000000) (isub (64671389/50000000) (9884681897/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1463017041/10000000000) (1766969739/5000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-1500849153/2500000000) (-1763808597/10000000000) hT hi2 (by norm_num)
  have hY := iadd (-4540379571/10000000000) (1770130881/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33848514063/10000000000) (-27065815267/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (19068201/2000000000) (156695507/2500000000) hM hi2 (by norm_num)
  have hYI := isub (-34475296091/10000000000) (-1697572267/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-23310119629/1000000000) (-1377/64) hm hsq (by norm_num)
  have hwi := imul_nn (0) (613/256) hT h2s (by norm_num)
  have g1 := imul_nx (62955452067/5000000000) (41188275997/2500000000) hw hr2 (by norm_num)
  have g2 := imul_px (-1500849153/5000000000) (0) hwi hi2 (by norm_num)
  have hZ := iadd (30727301457/2500000000) (41188275997/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2115532129/1250000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_nx (512830329/625000000) (7305182027/2500000000) hw hi2 (by norm_num)
  have hZI := isub (-2307249257/500000000) (-512830329/625000000) g3 g4 (by norm_num)
  have hPR2 : (-17976968973/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-5066072737/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25354876263/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (19586126533/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5066072737/10000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (5066072737/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (25354876263/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (613/128) (5931643/8388608) (5066072737/10000000000) (25354876263/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (613/128) ≤ t) (h4 : t ≤ (317/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (613/128) ≤ t ∧ t ≤ (317/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1740387/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1800093/524288) := imul_nn (1740387/524288) (1800093/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (6915/2048) (29853/524288) (by norm_num) hx2
  have hc2 : (-1971590227/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9577164947/10000000000) := cos_encl2 _ (6915/2048) (isub (-1971590227/2000000000) (-9577164947/10000000000) (imul_py (-9725440931/10000000000) (-9709675151/10000000000) pt9.1 hd2.1 (by norm_num)) (imul_nx (-33127551/2500000000) (33127551/2500000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2880954241/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1769646923/10000000000) := sin_encl2 _ (6915/2048) (iadd (-2880954241/10000000000) (-1769646923/10000000000) (imul_py (-581796717/2500000000) (-290426787/1250000000) pt9.2 hd2.1 (by norm_num)) (imul_nx (-553767373/10000000000) (553767373/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-348531287/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-355913439/625000000) := imul_px (-348531287/500000000) (-355913439/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-2037142761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1052238111/10000000000) := imul_px (-2037142761/10000000000) (-1052238111/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (151468713/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (269086561/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2037142761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1052238111/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-269086561/1250000000) (-151468713/2000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-10090222739/10000000000) (-2519617039/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-348531287/250000000) (-355913439/312500000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-26184166707/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-17185807691/10000000000) := iadd (-26184166707/10000000000) (-17185807691/10000000000) (iadd (-12242915227/10000000000) (-5796577643/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14507862667/10000000000) (533127749/250000000) hT hS2 (by norm_num)
  have f2 := imul_nx (263059527/10000000000) (1018571381/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-2037142761/5000000000) (-1052238111/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (3898441877/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (5027267191/2000000000) := isub (3898441877/2500000000) (5027267191/2000000000) (isub (6744645643/5000000000) (21062050433/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (355913439/2500000000) (348531287/1000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-10090222739/10000000000) (-2519617039/5000000000) hT hi2 (by norm_num)
  have hY := iadd (-8666568983/10000000000) (-194240151/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34526380619/10000000000) (-27271867263/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (263059527/10000000000) (1018571381/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-4443119/1250000) (-2753492679/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-249084472657/10000000000) (-230601196289/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (317/128) hT h2s (by norm_num)
  have g1 := imul_nx (131318503693/10000000000) (86813731827/5000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-504511137/1000000000) (0) hwi hi2 (by norm_num)
  have hZ := iadd (126273392323/10000000000) (86813731827/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1726319031/1000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_nx (24264736717/10000000000) (12685515759/2500000000) hw hi2 (by norm_num)
  have hZI := isub (-34002626673/5000000000) (-24264736717/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-20145814757/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-2809022773/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (663191967/250000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (41897781259/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2809022773/5000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (2809022773/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (663191967/250000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (317/64) (5931643/8388608) (2809022773/5000000000) (663191967/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c4
end EM



namespace EM
namespace RB2_G3s_c5

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4921226031/5000000000) ≤ Real.cos (3399/1024) ∧ Real.cos (3399/1024) ≤ (-9842452061/10000000000)) ∧ ((-442022159/2500000000) ≤ Real.sin (3399/1024) ∧ Real.sin (3399/1024) ≤ (-353617727/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-939837597/1000000000) ≤ Real.cos (1787/512) ∧ Real.cos (1787/512) ≤ (-9398375969/10000000000)) ∧ ((-3416215617/10000000000) ≤ Real.sin (1787/512) ∧ Real.sin (1787/512) ≤ (-53378369/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-8949794227/10000000000) ≤ Real.cos (7381/2048) ∧ Real.cos (7381/2048) ≤ (-4474897113/5000000000)) ∧ ((-4461074233/10000000000) ≤ Real.sin (7381/2048) ∧ Real.sin (7381/2048) ≤ (-557634279/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt7 : ((4206071453/5000000000) ≤ Real.cos (5849/1024) ∧ Real.cos (5849/1024) ≤ (8412142907/10000000000)) ∧ ((-2703509373/5000000000) ≤ Real.sin (5849/1024) ∧ Real.sin (5849/1024) ≤ (-1081403749/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp8 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp9 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt10 : ((-2297477777/2500000000) ≤ Real.cos (227/64) ∧ Real.cos (227/64) ≤ (-9189911107/10000000000)) ∧ ((-1577113/4000000) ≤ Real.sin (227/64) ∧ Real.sin (227/64) ≤ (-3942782499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (37/8) ≤ t) (h4 : t ≤ (317/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (37/8) ≤ t ∧ t ≤ (317/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1680567/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1800009/524288) := imul_nn (1680567/524288) (1800009/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3399/1024) (59721/524288) (by norm_num) hx2
  have hc2 : (-502192643/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4788598667/5000000000) := cos_encl2 _ (3399/1024) (isub (-502192643/500000000) (-4788598667/5000000000) (imul_py (-4921226031/5000000000) (-2444649533/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-100700399/5000000000) (100700399/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-1444615111/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-63547639/1000000000) := sin_encl2 _ (3399/1024) (iadd (-1444615111/5000000000) (-63547639/1000000000) (imul_py (-442022159/2500000000) (-219577247/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-560570793/5000000000) (560570793/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5972112247/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-191543901/400000000) := imul_px (-5972112247/10000000000) (-191543901/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-1717947031/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-317738119/10000000000) := imul_px (-1717947031/10000000000) (-317738119/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4027887753/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (208456099/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1717947031/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-317738119/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1302850619/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-2127301597/2500000000) (-3673847/25000000) hT hI2 (by norm_num)
  have e3 := icmul (-5972112247/5000000000) (-191543901/200000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-21756281501/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-220934677/200000000) := iadd (-21756281501/10000000000) (-220934677/200000000) (iadd (-9812057007/10000000000) (-3673847/25000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18628980857/10000000000) (6453181971/2500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (214743379/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1717947031/5000000000) (-317738119/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (18834970337/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (14624310973/5000000000) := isub (18834970337/10000000000) (14624310973/5000000000) (isub (18199494099/10000000000) (6453181971/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (746514031/5000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-2127301597/2500000000) (-3673847/25000000) hT hi2 (by norm_num)
  have hY := iadd (-2127301597/2500000000) (11744631/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14790309237/5000000000) (-22147263553/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (214743379/5000000000) hM hi2 (by norm_num)
  have hYI := isub (-1875631577/625000000) (-22147263553/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-247834472657/10000000000) (-1369/64) hm hsq (by norm_num)
  have hwi := imul_nn (37/16) (317/64) hT h2s (by norm_num)
  have g1 := imul_nx (102431093933/10000000000) (148009528939/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-2127301597/2500000000) (-3673847/50000000) hwi hi2 (by norm_num)
  have hZ := iadd (18784377509/2000000000) (147274759539/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-14790309237/5000000000) (-346050993/312500000) hwi hr2 (by norm_num)
  have g4 := imul_nx (6796616951/10000000000) (42576649649/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-72157268123/10000000000) (-17870248727/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-17854614151/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-655682341/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13451024637/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (21754540433/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (655682341/10000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (655682341/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (13451024637/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (317/64) (9975795/16777216) (655682341/10000000000) (13451024637/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (317/64) ≤ t) (h4 : t ≤ (655/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (317/64) ≤ t ∧ t ≤ (655/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (3600017/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3719535/1048576) := imul_nn (3600017/1048576) (3719535/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1787/512) (59759/1048576) (by norm_num) hx2
  have hc2 : (-2398267057/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9188421071/10000000000) := cos_encl2 _ (1787/512) (isub (-2398267057/2500000000) (-9188421071/10000000000) (imul_py (-939837597/1000000000) (-9383113329/10000000000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-97346129/5000000000) (97346129/5000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-987958731/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-718762123/2500000000) := sin_encl2 _ (1787/512) (iadd (-987958731/2500000000) (-718762123/2500000000) (imul_py (-3416215617/10000000000) (-3410667799/10000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-535619307/10000000000) (535619307/10000000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1695831299/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2731733293/5000000000) := imul_px (-1695831299/2500000000) (-2731733293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-698592483/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-26711151/156250000) := imul_px (-698592483/2500000000) (-26711151/156250000) hp2 hs2 (by norm_num)
  have hS2 : (804168701/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2268266707/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-698592483/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-26711151/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2268266707/10000000000) (-804168701/10000000000) hM hS2 (by norm_num)
  have e2 := imul_px (-14299314887/10000000000) (-8467434867/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1695831299/1250000000) (-2731733293/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-15067115993/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-1009926837/500000000) := iadd (-15067115993/5000000000) (-1009926837/500000000) (iadd (-8283790797/5000000000) (-579475223/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3983148097/2500000000) (290178651/125000000) hT hS2 (by norm_num)
  have f2 := imul_nx (26711151/625000000) (698592483/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (-698592483/1250000000) (-26711151/78125000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (71817739/40000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (3546956691/1250000000) := isub (71817739/40000000) (3546956691/1250000000) (isub (7267703711/5000000000) (178022763/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (682933323/5000000000) (1695831299/5000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-14299314887/10000000000) (-8467434867/10000000000) hT hi2 (by norm_num)
  have hY := iadd (-12933448241/10000000000) (-5075772269/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-17355773451/5000000000) (-27061232933/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (26711151/625000000) (698592483/5000000000) hM hi2 (by norm_num)
  have hYI := isub (-9027182967/2500000000) (-27488611349/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-132803039551/5000000000) (-15411529541/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (655/256) hT h2s (by norm_num)
  have g1 := imul_nx (67360301349/5000000000) (180169240859/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-1787414361/2500000000) (0) hwi hi2 (by norm_num)
  have hZ := iadd (63785472627/5000000000) (180169240859/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-17355773451/10000000000) (0) hwi hr2 (by norm_num)
  have g4 := imul_nx (42153952533/10000000000) (1855504103/250000000) hw hi2 (by norm_num)
  have hZI := isub (-91575937571/10000000000) (-42153952533/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-111404449/50000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-1556190229/2500000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13941538179/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (22336802387/5000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1556190229/2500000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (1556190229/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (13941538179/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (1/2) (3/4) (655/128) (5931643/8388608) (1556190229/2500000000) (13941538179/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (655/128) ≤ t) (h4 : t ≤ (169/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (655/128) ≤ t ∧ t ≤ (169/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (3719261/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3838883/1048576) := imul_nn (3719261/1048576) (3838883/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (7381/2048) (59811/1048576) (by norm_num) hx2
  have hc2 : (-9204254859/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-8680774131/10000000000) := cos_encl2 _ (7381/2048) (isub (-9204254859/10000000000) (-8680774131/10000000000) (imul_py (-8949794227/10000000000) (-8935234763/10000000000) pt6.1 hd2.1 (by norm_num)) (imul_nx (-31807579/1250000000) (31807579/1250000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-77680819/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-985829701/2500000000) := sin_encl2 _ (7381/2048) (iadd (-77680819/156250000) (-985829701/2500000000) (imul_py (-4461074233/10000000000) (-4453816987/10000000000) pt6.2 hd2.1 (by norm_num)) (imul_nx (-510498183/10000000000) (510498183/10000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3254196281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-258080899/500000000) := imul_px (-3254196281/5000000000) (-258080899/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1757716699/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-586177711/2500000000) := imul_px (-1757716699/5000000000) (-586177711/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1745803719/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (241919101/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1757716699/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-586177711/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp8 rp9 h1 h2
  have hx3 : (5894865/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6083887/1048576) := imul_nn (5894865/1048576) (6083887/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (5849/1024) (94511/1048576) (by norm_num) hx3
  have hc3 : (1578124781/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4449746089/5000000000) := cos_encl2 _ (5849/1024) (isub (1578124781/2000000000) (4449746089/5000000000) (imul_nn (1047246647/1250000000) (8412142907/10000000000) pt7.1 hd3.1 (by norm_num)) (imul_nx (-487349271/10000000000) (487349271/10000000000) pt7.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-1541307003/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2313423211/5000000000) := sin_encl2 _ (5849/1024) (iadd (-1541307003/2500000000) (-2313423211/5000000000) (imul_py (-2703509373/5000000000) (-673131961/1250000000) pt7.2 hd3.1 (by norm_num)) (imul_px (-379104633/5000000000) (379104633/5000000000) pt7.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (173077363/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (642265713/1250000000) := imul_nn (173077363/500000000) (642265713/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (-3559497091/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-2029756803/10000000000) := imul_px (-3559497091/10000000000) (-2029756803/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (3476577349/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2494126931/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-7074930489/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-4374467647/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-2494126931/5000000000) (-869144337/5000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-18682238323/5000000000) (-11192485581/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (519232089/500000000) (1926797139/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-3996011091/1250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-2177220681/2500000000) := iadd (-3996011091/1250000000) (-2177220681/2500000000) (iadd (-10588182627/2500000000) (-6030814959/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17790298153/5000000000) (26344215709/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (1093616911/10000000000) (707493049/2000000000) hM hI3 (by norm_num)
  have f3 := icmul (-10678491273/10000000000) (-6089270409/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (3813240147/1000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (3113665289/500000000) := isub (3813240147/1000000000) (3113665289/500000000) (isub (32043131061/10000000000) (51594814507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-642265713/2500000000) (-173077363/2000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-4699648503/2500000000) (-519332307/500000000) hT hi3 (by norm_num)
  have hY := iadd (-667739277/312500000) (-2250406591/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17713386369/10000000000) (217085811/80000000) hT hr3 (by norm_num)
  have v2 := imul_nx (634299/12500000) (889874273/5000000000) hM hi3 (by norm_num)
  have hYI := isub (15933637823/10000000000) (1065131487/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-28945/1024) (-263106079101/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (169/64) hT h2s (by norm_num)
  have g1 := imul_py (-72618676027/5000000000) (-1138442659/125000000) hw hr3 (by norm_num)
  have g2 := imul_px (-4699648503/5000000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-7731832453/500000000) (-1138442659/125000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (3391965797/2500000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (13351033849/2500000000) (20122977207/2000000000) hw hi3 (by norm_num)
  have hZI := isub (-20122977207/2000000000) (-2489767013/625000000) g3 g4 (by norm_num)
  have hPR2 : (-1225501389/400000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-554926867/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43014453/19531250) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (53199923753/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (554926867/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (554926867/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (43014453/19531250)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (169/32) (9686333/16777216) (554926867/10000000000) (43014453/19531250) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (317/64) ≤ t) (h4 : t ≤ (169/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (317/64) ≤ t ∧ t ≤ (169/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (3599831/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3838505/1048576) := imul_nn (3599831/1048576) (3838505/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (227/64) (119337/1048576) (by norm_num) hx2
  have hc2 : (-9638633791/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-86816727/100000000) := cos_encl2 _ (227/64) (isub (-9638633791/10000000000) (-86816727/100000000) (imul_py (-2297477777/2500000000) (-9130395383/10000000000) pt10.1 hd2.1 (by norm_num)) (imul_nx (-448722683/10000000000) (448722683/10000000000) pt10.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4988673711/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-287135703/1000000000) := sin_encl2 _ (227/64) (iadd (-4988673711/10000000000) (-287135703/1000000000) (imul_py (-1577113/4000000) (-3917248241/10000000000) pt10.2 hd2.1 (by norm_num)) (imul_nx (-1045891211/10000000000) (1045891211/10000000000) pt10.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5731167483/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-868167063/2000000000) := imul_px (-5731167483/10000000000) (-868167063/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1483141967/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-358919543/2500000000) := imul_px (-1483141967/5000000000) (-358919543/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (4268832517/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1131832937/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1483141967/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-358919543/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-353697793/2500000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-15665687027/10000000000) (-1422218689/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (-5731167483/5000000000) (-868167063/1000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-5708562633/2000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-631710563/400000000) := iadd (-5708562633/2000000000) (-631710563/400000000) (iadd (-17080478199/10000000000) (-1422218689/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1057203053/500000000) (29887463493/10000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (92696373/1250000000) hM hI2 (by norm_num)
  have f3 := icmul (-1483141967/2500000000) (-358919543/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (1163692321/500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (35820031361/10000000000) := isub (1163692321/500000000) (35820031361/10000000000) (isub (5100622519/2500000000) (29887463493/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (1432791871/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-15665687027/10000000000) (-1422218689/2000000000) hT hi2 (by norm_num)
  have hY := iadd (-15665687027/10000000000) (-2839150787/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3026772827/1000000000) (-21500699919/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (92696373/1250000000) hM hi2 (by norm_num)
  have hYI := isub (-15504649627/5000000000) (-21500699919/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-28817/1024) (-15333404541/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (317/128) (169/32) hT h2s (by norm_num)
  have g1 := imul_nx (106495654289/10000000000) (32256846359/2000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-15665687027/10000000000) (-1777773361/5000000000) hwi hi2 (by norm_num)
  have hZ := iadd (45414983631/5000000000) (157728685073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3026772827/1000000000) (-10750349959/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (35222134723/10000000000) (5217248787/625000000) hw hi2 (by norm_num)
  have hZI := isub (-56871854431/5000000000) (-22986242341/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-21919080409/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-86743251/625000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3660609397/1250000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (49409160793/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (86743251/625000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (86743251/625000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (3660609397/1250000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (169/32) (9975795/16777216) (86743251/625000000) (3660609397/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

end RB2_G3s_c5
end EM



namespace EM
namespace RB2_G3s_c6

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4192747831/5000000000) ≤ Real.cos (3807/1024) ∧ Real.cos (3807/1024) ≤ (-8385495661/10000000000)) ∧ ((-2724126581/5000000000) ≤ Real.sin (3807/1024) ∧ Real.sin (3807/1024) ≤ (-5448253161/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((288903757/312500000) ≤ Real.cos (12067/2048) ∧ Real.cos (12067/2048) ≤ (369796809/400000000)) ∧ ((-3812013909/10000000000) ≤ Real.sin (12067/2048) ∧ Real.sin (12067/2048) ≤ (-953003477/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-1928970847/2500000000) ≤ Real.cos (3923/1024) ∧ Real.cos (3923/1024) ≤ (-7715883387/10000000000)) ∧ ((-318061093/500000000) ≤ Real.sin (3923/1024) ∧ Real.sin (3923/1024) ≤ (-6361221859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt7 : ((4889193921/5000000000) ≤ Real.cos (3109/512) ∧ Real.cos (3109/512) ≤ (9778387843/10000000000)) ∧ ((-523398223/2500000000) ≤ Real.sin (3109/512) ∧ Real.sin (3109/512) ≤ (-2093592891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt8 : ((-4031810381/5000000000) ≤ Real.cos (3865/1024) ∧ Real.cos (3865/1024) ≤ (-8063620761/10000000000)) ∧ ((-5914221861/10000000000) ≤ Real.sin (3865/1024) ∧ Real.sin (3865/1024) ≤ (-295711093/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp9 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp10 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt11 : ((-6521642453/10000000000) ≤ Real.cos (2049/512) ∧ Real.cos (2049/512) ≤ (-1630410613/2500000000)) ∧ ((-1895194247/2500000000) ≤ Real.sin (2049/512) ∧ Real.sin (2049/512) ≤ (-7580776987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((4991125763/5000000000) ≤ Real.cos (6495/1024) ∧ Real.cos (6495/1024) ≤ (9982251527/10000000000)) ∧ ((74441091/1250000000) ≤ Real.sin (6495/1024) ∧ Real.sin (6495/1024) ≤ (595528729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (169/32) ≤ t) (h4 : t ≤ (697/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169/32) ≤ t ∧ t ≤ (697/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (479813/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (494779/131072) := imul_nn (479813/131072) (494779/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3807/1024) (7483/131072) (by norm_num) hx2
  have hc2 : (-2174135143/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4030392549/5000000000) := cos_encl2 _ (3807/1024) (isub (-2174135143/2500000000) (-4030392549/5000000000) (imul_py (-4192747831/5000000000) (-1046478751/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-31104491/1000000000) (31104491/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-5926987477/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-99212799/200000000) := sin_encl2 _ (3807/1024) (iadd (-5926987477/10000000000) (-99212799/200000000) (imul_py (-2724126581/5000000000) (-1087874853/2000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-95746863/2000000000) (95746863/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3074692131/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-4792970381/10000000000) := imul_px (-3074692131/5000000000) (-4792970381/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2095507013/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-737403369/2500000000) := imul_px (-2095507013/5000000000) (-737403369/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1925307869/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5207029619/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2095507013/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-737403369/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (6083725/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6272883/1048576) := imul_nn (6083725/1048576) (6272883/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (12067/2048) (94579/1048576) (by norm_num) hx3
  have hc3 : (8863479369/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9588754591/10000000000) := cos_encl2 _ (12067/2048) (isub (8863479369/10000000000) (9588754591/10000000000) (imul_nn (1841462747/2000000000) (369796809/400000000) pt3.1 hd3.1 (by norm_num)) (imul_nx (-171917183/5000000000) (171917183/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-2322941593/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-74065953/250000000) := sin_encl2 _ (12067/2048) (iadd (-2322941593/5000000000) (-74065953/250000000) (imul_py (-3812013909/10000000000) (-3796507397/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-833869277/10000000000) (833869277/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (388833039/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (276803583/500000000) := imul_nn (388833039/1000000000) (276803583/500000000) hp3 hc3 (by norm_num)
  have hi3 : (-2682302691/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-324920817/2500000000) := imul_px (-2682302691/10000000000) (-324920817/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (483684133/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10743101279/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-6873316717/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-531162093/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-67144383/125000000) (-483684133/2500000000) hM hS3 (by norm_num)
  have e2 := imul_px (-9356839359/2500000000) (-22441598429/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (1166499117/1000000000) (830410749/500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-15566958453/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-7768119981/10000000000) := iadd (-15566958453/5000000000) (-7768119981/10000000000) (iadd (-10699727019/2500000000) (-24376334961/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20435654619/5000000000) (14624885921/2500000000) hT hS3 (by norm_num)
  have f2 := imul_nx (531162093/5000000000) (3436658359/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (-8046908073/10000000000) (-974762451/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (41333700683/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (65484127571/10000000000) := isub (41333700683/10000000000) (65484127571/10000000000) (isub (37434650879/10000000000) (28718609749/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-276803583/1000000000) (-972082597/10000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-14605976373/10000000000) (-6863952259/10000000000) hT hi3 (by norm_num)
  have hY := iadd (-17374012203/10000000000) (-979504357/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2566905609/1250000000) (7536410053/2500000000) hT hr3 (by norm_num)
  have v2 := imul_nx (324920817/10000000000) (670575673/5000000000) hM hi3 (by norm_num)
  have hYI := isub (9597046763/5000000000) (5964143879/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-300264282227/10000000000) (-28689/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (697/256) hT h2s (by norm_num)
  have g1 := imul_py (-33245691667/2000000000) (-108937803279/10000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-7302988187/10000000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-86765723261/5000000000) (-108937803279/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (7536410053/5000000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (36412708277/10000000000) (80539969223/10000000000) hw hi3 (by norm_num)
  have hZI := isub (-80539969223/10000000000) (-21339888171/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-32036217437/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-210716397/1000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24186119617/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (55294306137/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (210716397/1000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (210716397/1000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (24186119617/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (697/128) (9686333/16777216) (210716397/1000000000) (24186119617/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (697/128) ≤ t) (h4 : t ≤ (359/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (697/128) ≤ t ∧ t ≤ (359/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (61833/16384) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (63703/16384) := imul_nn (61833/16384) (63703/16384) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3923/1024) (935/16384) (by norm_num) hx2
  have hc2 : (-4039452389/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1835074419/2500000000) := cos_encl2 _ (3923/1024) (isub (-4039452389/5000000000) (-1835074419/2500000000) (imul_py (-1928970847/2500000000) (-3851659533/5000000000) pt6.1 hd2.1 (by norm_num)) (imul_nx (-36302139/1000000000) (36302139/1000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-6801550899/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5910534391/10000000000) := sin_encl2 _ (3923/1024) (iadd (-6801550899/10000000000) (-5910534391/10000000000) (imul_py (-318061093/500000000) (-635086343/1000000000) pt6.2 hd2.1 (by norm_num)) (imul_nx (-440329039/10000000000) (440329039/10000000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-57126497/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-272785381/625000000) := imul_px (-57126497/100000000) (-272785381/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-2404711949/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1757211979/5000000000) := imul_px (-2404711949/5000000000) (-1757211979/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (42873503/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (352214619/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2404711949/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1757211979/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (784073/131072) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (807735/131072) := imul_nn (784073/131072) (807735/131072) hT hL3 (by norm_num)
  have hd3 := dtrig _ (3109/512) (11831/131072) (by norm_num) hx3
  have hc3 : (9549578511/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (4983681293/5000000000) := cos_encl2 _ (3109/512) (isub (9549578511/10000000000) (4983681293/5000000000) (imul_nn (4869276627/5000000000) (9778387843/10000000000) pt7.1 hd3.1 (by norm_num)) (imul_nx (-188974743/10000000000) (188974743/10000000000) pt7.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-29762231/100000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-601216967/5000000000) := sin_encl2 _ (3109/512) (iadd (-29762231/100000000) (-601216967/5000000000) (imul_py (-523398223/2500000000) (-1042532071/5000000000) pt7.2 hd3.1 (by norm_num)) (imul_px (-13791097/156250000) (13791097/156250000) pt7.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (837863209/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (179833161/312500000) := imul_nn (837863209/2000000000) (179833161/312500000) hp3 hc3 (by norm_num)
  have hi3 : (-171832371/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-16484287/312500000) := imul_px (-171832371/1000000000) (-16484287/312500000) hp3 hs3 (by norm_num)
  have hS3 : (1695333269/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (711880941/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-815968451/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-2020960571/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-711880941/1250000000) (-1059583293/5000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-36616584239/10000000000) (-11004761859/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (2513589627/2000000000) (539499483/312500000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-1858980227/625000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-214522089/312500000) := iadd (-1858980227/625000000) (-214522089/312500000) (iadd (-42311631767/10000000000) (-188505393/78125000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (23079048603/5000000000) (12778262891/2000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (202096057/2000000000) (815968451/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (-515497113/1000000000) (-49452861/312500000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (22238357477/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (680358053/100000000) := isub (22238357477/5000000000) (680358053/100000000) (isub (21447111701/5000000000) (6288083417/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-179833161/625000000) (-1047329011/10000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-9638722061/10000000000) (-2872387009/10000000000) hT hi3 (by norm_num)
  have hY := iadd (-12516052637/10000000000) (-195985801/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11406067513/5000000000) (80700131/25000000) hT hr3 (by norm_num)
  have v2 := imul_nx (16484287/1250000000) (171832371/2000000000) hM hi3 (by norm_num)
  have hYI := isub (21952973171/10000000000) (4018522263/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-318400878907/10000000000) (-148882141113/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (359/128) hT h2s (by norm_num)
  have g1 := imul_py (-183228916861/10000000000) (-24948573703/2000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-4819361031/10000000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-47012069473/2500000000) (-24948573703/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (80700131/50000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (3926745509/2500000000) (1709736811/312500000) hw hi3 (by norm_num)
  have hZI := isub (-1709736811/312500000) (108261041/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-33007388897/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-4071760209/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (26882859847/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (1426783693/250000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4071760209/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (4071760209/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (26882859847/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (359/64) (9686333/16777216) (4071760209/10000000000) (26882859847/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (169/32) ≤ t) (h4 : t ≤ (359/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (169/32) ≤ t ∧ t ≤ (359/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp9 rp10 h1 h2
  have hx2 : (479813/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (509627/131072) := imul_nn (479813/131072) (509627/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3865/1024) (14907/131072) (by norm_num) hx2
  have hc2 : (-4368126701/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1834709337/2500000000) := cos_encl2 _ (3865/1024) (isub (-4368126701/5000000000) (-1834709337/2500000000) (imul_py (-4031810381/5000000000) (-2002867497/2500000000) pt8.1 hd2.1 (by norm_num)) (imul_nx (-2101977/31250000) (2101977/31250000) pt8.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-6831308613/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4958885387/10000000000) := sin_encl2 _ (3865/1024) (iadd (-6831308613/10000000000) (-4958885387/10000000000) (imul_py (-5914221861/10000000000) (-5875972139/10000000000) pt8.2 hd2.1 (by norm_num)) (imul_nx (-28658961/312500000) (28658961/312500000) pt8.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5194608749/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3669417799/10000000000) := imul_px (-5194608749/10000000000) (-3669417799/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-507740187/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1239721051/5000000000) := imul_px (-507740187/1250000000) (-1239721051/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4805391251/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6330582201/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-507740187/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1239721051/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1582645551/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-5696210223/2500000000) (-13094553601/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-5194608749/5000000000) (-3669417799/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-34756703941/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-20433389199/10000000000) := iadd (-34756703941/10000000000) (-20433389199/10000000000) (iadd (-24367486443/10000000000) (-13094553601/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (793077267/312500000) (17755304767/5000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (507740187/5000000000) hM hI2 (by norm_num)
  have f3 := icmul (-507740187/625000000) (-1239721051/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (14660938187/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (21817226263/5000000000) := isub (14660938187/5000000000) (21817226263/5000000000) (isub (2436299217/1000000000) (17755304767/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (324663047/2500000000) hM hr2 (by norm_num)
  have u2 := imul_px (-5696210223/2500000000) (-13094553601/10000000000) hT hi2 (by norm_num)
  have hY := iadd (-5696210223/2500000000) (-11795901413/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7284627113/2500000000) (-77516451/40000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (507740187/5000000000) hM hi2 (by norm_num)
  have hYI := isub (-15076994413/5000000000) (-77516451/40000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-317150878907/10000000000) (-28561/1024) hm hsq (by norm_num)
  have hwi := imul_nn (169/64) (359/64) hT h2s (by norm_num)
  have g1 := imul_nx (6396621201/625000000) (164747473033/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-5696210223/2500000000) (-255753/390625) hwi hi2 (by norm_num)
  have hZ := iadd (19890274581/2500000000) (158200196233/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7284627113/2500000000) (-77516451/80000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (34577805603/5000000000) (128824197251/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-157962705703/10000000000) (-78845167581/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-1596481717/625000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-2449293909/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1013426667/312500000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (6928278953/1250000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2449293909/10000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (2449293909/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (1013426667/312500000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (359/64) (9975795/16777216) (2449293909/10000000000) (1013426667/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (359/64) ≤ t) (h4 : t ≤ (95/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (359/64) ≤ t ∧ t ≤ (95/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (4076991/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4315713/1048576) := imul_nn (4076991/1048576) (4315713/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (2049/512) (119361/1048576) (by norm_num) hx2
  have hc2 : (-7384573821/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2808229309/5000000000) := cos_encl2 _ (2049/512) (isub (-7384573821/10000000000) (-2808229309/5000000000) (imul_py (-6521642453/10000000000) (-3239694993/5000000000) pt11.1 hd2.1 (by norm_num)) (imul_nx (-107866421/1250000000) (107866421/1250000000) pt11.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4161572731/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3394647059/5000000000) := sin_encl2 _ (2049/512) (iadd (-4161572731/5000000000) (-3394647059/5000000000) (imul_py (-1895194247/2500000000) (-29420557/39062500) pt11.2 hd2.1 (by norm_num)) (imul_nx (-371184237/5000000000) (371184237/5000000000) pt11.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5221683457/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1669782749/5000000000) := imul_px (-5221683457/10000000000) (-1669782749/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1177070797/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4036937497/10000000000) := imul_px (-1177070797/2000000000) (-4036937497/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4778316543/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3330217251/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1177070797/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4036937497/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (6461879/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6839881/1048576) := imul_nn (6461879/1048576) (6839881/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (6495/1024) (189001/1048576) (by norm_num) hx3
  have hc3 : (9712756501/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (10089592841/10000000000) := cos_encl2 _ (6495/1024) (isub (9712756501/10000000000) (10089592841/10000000000) (imul_nn (1964019563/2000000000) (9982251527/10000000000) pt12.1 hd3.1 (by norm_num)) (imul_px (-53670657/5000000000) (53670657/5000000000) pt12.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-303350019/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (598695911/2500000000) := sin_encl2 _ (6495/1024) (iadd (-303350019/2500000000) (598695911/2500000000) (imul_nn (585854839/10000000000) (595528729/10000000000) pt12.2 hd3.1 (by norm_num)) (imul_px (-359850983/2000000000) (359850983/2000000000) pt12.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4260900793/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5825230843/10000000000) := imul_nn (4260900793/10000000000) (5825230843/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (-140111413/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (276525877/2000000000) := imul_px (-140111413/2000000000) (276525877/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (1129902167/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2497133069/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-131718221/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-165894257/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-6242832673/10000000000) (-1129902167/5000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-1955192343/500000000) (-2977801913/2000000000) hT hI3 (by norm_num)
  have e3 := icmul (12782702379/10000000000) (17475692529/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-16281988577/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (32687863/1000000000) := iadd (-16281988577/5000000000) (32687863/1000000000) (iadd (-45346679533/10000000000) (-17148813899/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (792255621/156250000) (37066818993/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (165894257/2500000000) (131718221/400000000) hM hI3 (by norm_num)
  have f3 := icmul (-420334239/2000000000) (829577631/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1351984877/312500000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (75571732153/10000000000) := isub (1351984877/312500000) (75571732153/10000000000) (isub (47411404219/10000000000) (36735030479/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1456307711/5000000000) (-532612599/5000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-2079778787/5000000000) (4104680987/5000000000) hT hi3 (by norm_num)
  have hY := iadd (-1768043249/2500000000) (893017097/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4780198077/2000000000) (34587308131/10000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (-691314693/10000000000) (350278533/10000000000) hM hi3 (by norm_num)
  have hYI := isub (5887677963/2500000000) (4409827853/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-9121/256) (-157950439453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (95/32) hT h2s (by norm_num)
  have g1 := imul_py (-20754660359/1000000000) (-134602230543/10000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-2079778787/10000000000) (4104680987/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-209626382377/10000000000) (-32624387389/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (8646827033/5000000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (-49261572737/10000000000) (3120010249/1250000000) hw hi3 (by norm_num)
  have hZI := isub (-3120010249/1250000000) (66555226803/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-41959000609/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (59508299/2500000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (24930869041/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (4102820783/625000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (24930869041/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (95/16) (9686333/16777216) (0) (24930869041/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

end RB2_G3s_c6
end EM



namespace EM
namespace RB2_G3s_c7

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-6521642453/10000000000) ≤ Real.cos (2049/512) ∧ Real.cos (2049/512) ≤ (-1630410613/2500000000)) ∧ ((-1895194247/2500000000) ≤ Real.sin (2049/512) ∧ Real.sin (2049/512) ≤ (-7580776987/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4643466751/10000000000) ≤ Real.cos (4331/1024) ∧ Real.cos (4331/1024) ≤ (-18573867/40000000)) ∧ ((-1771307049/2000000000) ≤ Real.sin (4331/1024) ∧ Real.sin (4331/1024) ≤ (-2214133811/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4565603969/5000000000) ≤ Real.cos (215/512) ∧ Real.cos (215/512) ≤ (9131207939/10000000000)) ∧ ((4076891167/10000000000) ≤ Real.sin (215/512) ∧ Real.sin (215/512) ≤ (127402849/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 3 4 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 2 4 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-2530639727/10000000000) ≤ Real.cos (9127/2048) ∧ Real.cos (9127/2048) ≤ (-1265319863/5000000000)) ∧ ((-9674495469/10000000000) ≤ Real.sin (9127/2048) ∧ Real.sin (9127/2048) ≤ (-2418623867/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((7103776307/10000000000) ≤ Real.cos (1599/2048) ∧ Real.cos (1599/2048) ≤ (1775944077/2500000000)) ∧ ((439887957/625000000) ≤ Real.sin (1599/2048) ∧ Real.sin (1599/2048) ≤ (7038207313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((-872147519/1000000000) ≤ Real.cos (5387/2048) ∧ Real.cos (5387/2048) ≤ (-8721475189/10000000000)) ∧ ((30577687/62500000) ≤ Real.sin (5387/2048) ∧ Real.sin (5387/2048) ≤ (4892429921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (359/64) ≤ t) (h4 : t ≤ (95/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (359/64) ≤ t ∧ t ≤ (95/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (4076991/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4315713/1048576) := imul_nn (4076991/1048576) (4315713/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (2049/512) (119361/1048576) (by norm_num) hx2
  have hc2 : (-7384573821/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2808229309/5000000000) := cos_encl2 _ (2049/512) (isub (-7384573821/10000000000) (-2808229309/5000000000) (imul_py (-6521642453/10000000000) (-3239694993/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-107866421/1250000000) (107866421/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4161572731/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3394647059/5000000000) := sin_encl2 _ (2049/512) (iadd (-4161572731/5000000000) (-3394647059/5000000000) (imul_py (-1895194247/2500000000) (-29420557/39062500) pt0.2 hd2.1 (by norm_num)) (imul_nx (-371184237/5000000000) (371184237/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-878179009/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2808228639/10000000000) := imul_px (-878179009/2000000000) (-2808228639/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-309310827/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3394646249/10000000000) := imul_px (-309310827/625000000) (-3394646249/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1121820991/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7191771361/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-309310827/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3394646249/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1797942841/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-5876905713/2000000000) (-9520921901/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-878179009/1000000000) (-2808228639/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-4995532687/1250000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-616457527/250000000) := iadd (-4995532687/1250000000) (-616457527/250000000) (iadd (-15591235703/5000000000) (-9520921901/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15731786553/5000000000) (5337642807/1250000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (309310827/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (-309310827/312500000) (-3394646249/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (4626952787/1250000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1314977223/250000000) := isub (4626952787/1250000000) (1314977223/250000000) (isub (15113164899/5000000000) (5337642807/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (548861881/5000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-5876905713/2000000000) (-9520921901/5000000000) hT hi2 (by norm_num)
  have hY := iadd (-5876905713/2000000000) (-448603001/250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2607093933/1000000000) (-15752407521/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (309310827/2500000000) hM hi2 (by norm_num)
  have hYI := isub (-13654091319/5000000000) (-15752407521/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-9089/256) (-157325439453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (359/128) (95/16) hT h2s (by norm_num)
  have g1 := imul_nx (88361160943/10000000000) (9743370377/625000000) hw hr2 (by norm_num)
  have g2 := imul_px (-5876905713/2000000000) (-9520921901/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (29488316189/5000000000) (146373004131/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2607093933/1000000000) (-98452547/125000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (53406421291/5000000000) (175707881663/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-201778820993/10000000000) (-57344523171/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-14267420897/5000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-483395203/1250000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (36484375181/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (2458978799/400000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (483395203/1250000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (483395203/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (36484375181/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (95/16) (9975795/16777216) (483395203/1250000000) (36484375181/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (95/16) ≤ t) (h4 : t ≤ (401/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (95/16) ≤ t ∧ t ≤ (401/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (2157739/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2277205/524288) := imul_nn (2157739/524288) (2277205/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4331/1024) (59733/524288) (by norm_num) hx2
  have hc2 : (-5652506477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-450536243/1250000000) := cos_encl2 _ (4331/1024) (isub (-5652506477/10000000000) (-450536243/1250000000) (imul_py (-4643466751/10000000000) (-461332967/1000000000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-504519863/5000000000) (504519863/5000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-9385573101/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2067504151/2500000000) := sin_encl2 _ (4331/1024) (iadd (-9385573101/10000000000) (-2067504151/2500000000) (imul_py (-1771307049/2000000000) (-439952723/500000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-16532433/312500000) (16532433/312500000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3996926603/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-535780781/2500000000) := imul_px (-3996926603/10000000000) (-535780781/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-132732079/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-98347603/200000000) := imul_px (-132732079/200000000) (-98347603/200000000) hp2 hs2 (by norm_num)
  have hS2 : (6003073397/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1964219219/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-132732079/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-98347603/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3r : (10436816742338191/1600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (440543527756268599/64000000000000000) := imul_nn (10436816742338191/1600000000000000) (440543527756268599/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (125585/524288) (314735/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (215/512) (94575/524288) (by norm_num) hx3
  have hc3r : (8247224593/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (9866628133/10000000000) := cos_encl2 _ (215/512) (isub (8247224593/10000000000) (9866628133/10000000000) (imul_nn (8982644787/10000000000) (9131207939/10000000000) pt6.1 hd3.1 (by norm_num)) (imul_px (-367710097/5000000000) (367710097/5000000000) pt6.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1181702559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (5724046913/10000000000) := sin_encl2 _ (215/512) (iadd (1181702559/5000000000) (5724046913/10000000000) (imul_nn (4010560863/10000000000) (127402849/312500000) pt6.2 hd3.1 (by norm_num)) (imul_px (-329431149/2000000000) (329431149/2000000000) pt6.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (8247224593/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9866628133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1181702559/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5724046913/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (3617984843/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (5696502071/10000000000) := imul_nn (3617984843/10000000000) (5696502071/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (32400157/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3304780991/10000000000) := imul_nn (32400157/312500000) (3304780991/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (30065807/31250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (13553378947/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2799899463/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-1612599159/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp10 rp11 h1 h2
  have hx4r : (13169796430630101/1600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (27795201940471639/3200000000000000) := imul_nn (13169796430630101/1600000000000000) (27795201940471639/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 1 (127649/65536) (157471/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (4455/2048) (14911/65536) (by norm_num) hx4
  have hc4r : (-3777759557/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29314657/80000000) := cos_encl2 _ (4455/2048) (isub (-3777759557/5000000000) (-29314657/80000000) (imul_py (-710434989/1250000000) (-5536371327/10000000000) pt9.1 hd4.1 (by norm_num)) (imul_px (-936019601/5000000000) (936019601/5000000000) pt9.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1344357827/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2380252453/2500000000) := sin_encl2 _ (4455/2048) (iadd (1344357827/2000000000) (2380252453/2500000000) (imul_nn (8014916103/10000000000) (2056970711/2500000000) pt9.2 hd4.1 (by norm_num)) (imul_nx (-161640871/1250000000) (161640871/1250000000) pt9.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3777759557/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-29314657/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1344357827/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2380252453/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-1888880229/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-647768239/5000000000) := imul_px (-1888880229/5000000000) (-647768239/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (2376510297/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4760506041/10000000000) := imul_nn (2376510297/10000000000) (4760506041/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2921648891/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (12257842469/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-3223288629/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1573953441/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1225784247/2000000000) (-292164889/2000000000) hM hS4 (by norm_num)
  have e2 := imul_px (-20195917817/10000000000) (9861802029/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (-1888880229/1250000000) (-647768239/1250000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-10358970221/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (13080633701/10000000000) := iadd (-10358970221/2500000000) (13080633701/10000000000) (iadd (-6581209763/2500000000) (18262779613/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1734729029/500000000) (3840152211/500000000) hT hS4 (by norm_num)
  have f2 := imul_nx (-1573953441/10000000000) (322328863/2000000000) hM hI4 (by norm_num)
  have f3 := icmul (2376510297/2500000000) (4760506041/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (14040912101/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (68870956473/10000000000) := isub (14040912101/10000000000) (68870956473/10000000000) (isub (6616587253/2000000000) (78376997661/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (323884119/10000000000) (1888880229/10000000000) hM hr4 (by norm_num)
  have u2 := imul_nn (440954059/312500000) (466055401/156250000) hT hi4 (by norm_num)
  have hY := iadd (14434414007/10000000000) (31716425893/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2367003037/1000000000) (-3846123919/5000000000) hT hr4 (by norm_num)
  have v2 := imul_py (-2380253021/10000000000) (-297063787/5000000000) hM hi4 (by norm_num)
  have hYI := isub (-5768975699/2500000000) (-5311994817/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-396330566407/10000000000) (-9057/256) hm hsq (by norm_num)
  have hwi := imul_nn (0) (401/128) hT h2s (by norm_num)
  have g1 := imul_nx (22917331799/5000000000) (149724194207/10000000000) hw hr4 (by norm_num)
  have g2 := imul_nn (0) (466055401/312500000) hwi hi4 (by norm_num)
  have hZ := iadd (22917331799/5000000000) (164637967039/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2367003037/2000000000) (0) hwi hr4 (by norm_num)
  have g4 := imul_py (-94336702781/5000000000) (-84078334999/10000000000) hw hi4 (by norm_num)
  have hZI := isub (36121659907/5000000000) (94336702781/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-56339205007/10000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (1858676869/2000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18201978671/10000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (84339603821/10000000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_zero
  have hdI : (18201978671/10000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (1/2) (3/4) (401/64) (4194305/8388608) (0) (18201978671/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (95/16) ≤ t) (h4 : t ≤ (401/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (95/16) ≤ t ∧ t ≤ (401/64) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (2157739/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2277205/524288) := imul_nn (2157739/524288) (2277205/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4331/1024) (59733/524288) (by norm_num) hx2
  have hc2 : (-5652506477/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-450536243/1250000000) := cos_encl2 _ (4331/1024) (isub (-5652506477/10000000000) (-450536243/1250000000) (imul_py (-4643466751/10000000000) (-461332967/1000000000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-504519863/5000000000) (504519863/5000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-9385573101/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2067504151/2500000000) := sin_encl2 _ (4331/1024) (iadd (-9385573101/10000000000) (-2067504151/2500000000) (imul_py (-1771307049/2000000000) (-439952723/500000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-16532433/312500000) (16532433/312500000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-840250341/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-901072271/5000000000) := imul_px (-840250341/2500000000) (-901072271/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-348793541/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1033751829/2500000000) := imul_px (-348793541/625000000) (-1033751829/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1659749659/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4098927729/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-348793541/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1033751829/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-409892773/2000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-17483276243/5000000000) (-12275802969/5000000000) hT hI2 (by norm_num)
  have e3 := icmul (-840250341/1250000000) (-901072271/2500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-43738019079/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-14077947511/5000000000) := iadd (-43738019079/10000000000) (-14077947511/5000000000) (iadd (-37016016351/10000000000) (-12275802969/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39419054401/10000000000) (10272937621/2000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (348793541/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (-348793541/312500000) (-1033751829/1250000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (46293894869/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (62526081417/10000000000) := isub (46293894869/10000000000) (62526081417/10000000000) (isub (38023880237/10000000000) (10272937621/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (840250341/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-17483276243/5000000000) (-12275802969/5000000000) hT hi2 (by norm_num)
  have hY := iadd (-17483276243/5000000000) (-23711355597/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5264693543/2500000000) (-5350116609/5000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (348793541/2500000000) hM hi2 (by norm_num)
  have hYI := isub (-1403371771/625000000) (-5350116609/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-395080566407/10000000000) (-9025/256) hm hsq (by norm_num)
  have hwi := imul_nn (95/32) (401/64) hT h2s (by norm_num)
  have g1 := imul_nx (15883158683/2500000000) (132786632259/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-17483276243/5000000000) (-12275802969/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (14283041123/5000000000) (12051082929/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5264693543/2500000000) (-5350116609/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (145775160261/10000000000) (11024123979/500000000) hw hi2 (by norm_num)
  have hZI := isub (-30192656719/1250000000) (-15112527687/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-6138417571/2000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-226053369/400000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (41579792571/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (67456169049/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (226053369/400000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (226053369/400000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (41579792571/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (401/64) (9975795/16777216) (226053369/400000000) (41579792571/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (401/64) ≤ t) (h4 : t ≤ (211/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (401/64) ≤ t ∧ t ≤ (211/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (4553595/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4792453/1048576) := imul_nn (4553595/1048576) (4792453/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (9127/2048) (119429/1048576) (by norm_num) hx2
  have hc2 : (-1816264821/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1412335597/10000000000) := cos_encl2 _ (9127/2048) (isub (-1816264821/5000000000) (-1412335597/10000000000) (imul_py (-2530639727/10000000000) (-314278189/1250000000) pt12.1 hd2.1 (by norm_num)) (imul_nx (-220377983/2000000000) (220377983/2000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2490681537/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4661757079/5000000000) := sin_encl2 _ (9127/2048) (iadd (-2490681537/2500000000) (-4661757079/5000000000) (imul_py (-9674495469/10000000000) (-9611744837/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-288230679/10000000000) (288230679/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2568586949/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-33591183/400000000) := imul_px (-2568586949/10000000000) (-33591183/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-88058911/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2771896699/5000000000) := imul_px (-88058911/125000000) (-2771896699/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (7431413051/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (366408817/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-88058911/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2771896699/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3r : (220271763877769189/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (231807192909158789/32000000000000000) := imul_nn (220271763877769189/32000000000000000) (231807192909158789/32000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (629467/1048576) (1007909/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1599/2048) (189221/1048576) (by norm_num) hx3
  have hc3r : (1143606233/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (130841523/156250000) := cos_encl2 _ (1599/2048) (isub (1143606233/2000000000) (130841523/156250000) (imul_nn (6988112329/10000000000) (1775944077/2500000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-317520291/2500000000) (317520291/2500000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2256679/4000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1040015093/1250000000) := sin_encl2 _ (1599/2048) (iadd (2256679/4000000) (1040015093/1250000000) (imul_nn (6923610931/10000000000) (7038207313/10000000000) pt13.2 hd3.1 (by norm_num)) (imul_px (-1281913431/10000000000) (1281913431/10000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (1143606233/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (130841523/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2256679/4000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1040015093/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1254224973/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4834650277/10000000000) := imul_nn (1254224973/5000000000) (4834650277/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2474963039/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4803625353/10000000000) := imul_nn (2474963039/10000000000) (4803625353/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9939862997/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6997435351/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4569749841/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-148033609/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp10 rp11 h1 h2
  have hx4r : (277952019404351079/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (14625405509824229/1600000000000000) := imul_nn (277952019404351079/32000000000000000) (14625405509824229/1600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 1 (2519533/1048576) (2996755/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (5387/2048) (238611/1048576) (by norm_num) hx4
  have hc4r : (-4917391379/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1845589681/2500000000) := cos_encl2 _ (5387/2048) (isub (-4917391379/5000000000) (-1845589681/2500000000) (imul_py (-872147519/1000000000) (-2123916573/2500000000) pt14.1 hd4.1 (by norm_num)) (imul_px (-69581723/625000000) (69581723/625000000) pt14.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2781125033/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (6877064241/10000000000) := sin_encl2 _ (5387/2048) (iadd (2781125033/10000000000) (6877064241/10000000000) (imul_nn (4765759353/10000000000) (4892429921/10000000000) pt14.2 hd4.1 (by norm_num)) (imul_nx (-24807929/125000000) (24807929/125000000) pt14.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-4917391379/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1845589681/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2781125033/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (6877064241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-614674069/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-652514203/2500000000) := imul_px (-614674069/1250000000) (-652514203/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (983275753/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (3438532941/10000000000) := imul_nn (983275753/10000000000) (3438532941/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1004494089/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1138481389/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-448309261/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (84323903/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-1138481389/2000000000) (-1255617611/10000000000) hM hS4 (by norm_num)
  have e2 := imul_px (-11824156759/5000000000) (17792343533/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (-614674069/312500000) (-652514203/625000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-49010290671/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (3048249337/5000000000) := iadd (-49010290671/10000000000) (3048249337/5000000000) (iadd (-29340720463/10000000000) (8268362961/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31468916381/10000000000) (18767154147/2500000000) hT hS4 (by norm_num)
  have f2 := imul_nx (-84323903/625000000) (448309261/2500000000) hM hI4 (by norm_num)
  have f3 := icmul (983275753/2500000000) (3438532941/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (15921547573/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (9060587003/1250000000) := isub (15921547573/10000000000) (9060587003/1250000000) (isub (29675679337/10000000000) (19104449759/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (652514203/10000000000) (614674069/2500000000) hM hr4 (by norm_num)
  have u2 := imul_nn (6160837139/10000000000) (1133641329/500000000) hT hi4 (by norm_num)
  have hY := iadd (3406675671/5000000000) (3141440357/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1621202857/500000000) (-4088409303/2500000000) hT hr4 (by norm_num)
  have v2 := imul_py (-1719266471/10000000000) (-122909469/5000000000) hM hi4 (by norm_num)
  have hYI := isub (-16089119101/5000000000) (-14634370741/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-44905/1024) (-196915283203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (211/64) hT h2s (by norm_num)
  have g1 := imul_nx (51396007631/5000000000) (215640148973/10000000000) hw hr4 (by norm_num)
  have g2 := imul_nn (0) (1133641329/1000000000) hwi hi4 (by norm_num)
  have hZ := iadd (51396007631/5000000000) (226976562263/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1621202857/1000000000) (0) hwi hr4 (by norm_num)
  have g4 := imul_py (-150788400113/10000000000) (-38724404673/10000000000) hw hi4 (by norm_num)
  have hZI := isub (22512376103/10000000000) (150788400113/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-29717275891/5000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (927312673/1250000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11853870389/5000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (1433050627/156250000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_zero
  have hdI : (11853870389/5000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (1/2) (3/4) (211/32) (4194305/8388608) (0) (11853870389/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

end RB2_G3s_c7
end EM



namespace EM
namespace RB2_G3s_c8

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-2530639727/10000000000) ≤ Real.cos (9127/2048) ∧ Real.cos (9127/2048) ≤ (-1265319863/5000000000)) ∧ ((-9674495469/10000000000) ≤ Real.sin (9127/2048) ∧ Real.sin (9127/2048) ≤ (-2418623867/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-28303169/1000000000) ≤ Real.cos (9593/2048) ∧ Real.cos (9593/2048) ≤ (-283031689/10000000000)) ∧ ((-9995993851/10000000000) ≤ Real.sin (9593/2048) ∧ Real.sin (9593/2048) ≤ (-199919877/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 2 2 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 1 2 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4165826807/10000000000) ≤ Real.cos (2337/2048) ∧ Real.cos (2337/2048) ≤ (520728351/1250000000)) ∧ ((909097833/1000000000) ≤ Real.sin (2337/2048) ∧ Real.sin (2337/2048) ≤ (9090978331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 2 2 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 1 2 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9983968529/10000000000) ≤ Real.cos (3159/1024) ∧ Real.cos (3159/1024) ≤ (-623998033/625000000)) ∧ ((283007249/5000000000) ≤ Real.sin (3159/1024) ∧ Real.sin (3159/1024) ≤ (566014499/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 2 2 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 1 2 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((989583461/5000000000) ≤ Real.cos (10059/2048) ∧ Real.cos (10059/2048) ≤ (1979166923/10000000000)) ∧ ((-1960437689/2000000000) ≤ Real.sin (10059/2048) ∧ Real.sin (10059/2048) ≤ (-2450547111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((4329747/62500000) ≤ Real.cos (3075/2048) ∧ Real.cos (3075/2048) ≤ (692759521/10000000000)) ∧ ((9975975353/10000000000) ≤ Real.sin (3075/2048) ∧ Real.sin (3075/2048) ≤ (4987987677/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (401/64) ≤ t) (h4 : t ≤ (211/32)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (401/64) ≤ t ∧ t ≤ (211/32) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (4553595/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4792453/1048576) := imul_nn (4553595/1048576) (4792453/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (9127/2048) (119429/1048576) (by norm_num) hx2
  have hc2 : (-1816264821/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1412335597/10000000000) := cos_encl2 _ (9127/2048) (isub (-1816264821/5000000000) (-1412335597/10000000000) (imul_py (-2530639727/10000000000) (-314278189/1250000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-220377983/2000000000) (220377983/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2490681537/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4661757079/5000000000) := sin_encl2 _ (9127/2048) (iadd (-2490681537/2500000000) (-4661757079/5000000000) (imul_py (-9674495469/10000000000) (-9611744837/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-288230679/10000000000) (288230679/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2159915629/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-70616763/1000000000) := imul_px (-2159915629/10000000000) (-70616763/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5923874003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4661755967/10000000000) := imul_px (-5923874003/10000000000) (-4661755967/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (7840084371/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (929383237/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5923874003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4661755967/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2323458093/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-2441284013/625000000) (-2920881473/1000000000) hT hI2 (by norm_num)
  have e3 := icmul (-2159915629/5000000000) (-70616763/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-45703833559/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-3062114999/1000000000) := iadd (-45703833559/10000000000) (-3062114999/1000000000) (iadd (-41384002301/10000000000) (-2920881473/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (49123028637/10000000000) (6128120719/1000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (1480968501/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-5923874003/5000000000) (-4661755967/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (5696557207/1000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (18282238799/2500000000) := isub (5696557207/1000000000) (18282238799/2500000000) (isub (5955257517/1250000000) (6128120719/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (134994727/2500000000) hM hr2 (by norm_num)
  have u2 := imul_px (-2441284013/625000000) (-2920881473/1000000000) hT hi2 (by norm_num)
  have hY := iadd (-2441284013/625000000) (-14334417911/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14241943679/10000000000) (-1106145389/2500000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (1480968501/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-786145609/500000000) (-1106145389/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-44777/1024) (-196290283203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (401/128) (211/32) hT h2s (by norm_num)
  have g1 := imul_nx (1732673051/625000000) (94447795039/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-2441284013/625000000) (-2920881473/2000000000) hwi hi2 (by norm_num)
  have hZ := iadd (-354305481/312500000) (39921693837/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-14241943679/10000000000) (-1106145389/5000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (183011479797/10000000000) (64759107967/2500000000) hw hi2 (by norm_num)
  have hZI := isub (-273278375547/10000000000) (-7408950823/400000000) g3 g4 (by norm_num)
  have hPR2 : (-7960455739/2500000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-3882035033/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23895631933/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (73272754179/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3882035033/5000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (3882035033/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (23895631933/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (211/32) (9975795/16777216) (3882035033/5000000000) (23895631933/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (211/32) ≤ t) (h4 : t ≤ (443/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (211/32) ≤ t ∧ t ≤ (443/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (1198073/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1257735/262144) := imul_nn (1198073/262144) (1257735/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (9593/2048) (29831/262144) (by norm_num) hx2
  have hc2 : (-1420538147/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (42815367/500000000) := cos_encl2 _ (9593/2048) (isub (-1420538147/10000000000) (42815367/500000000) (imul_py (-28303169/1000000000) (-281199117/10000000000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-1137506457/10000000000) (1137506457/10000000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-156690653/156250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9899063933/10000000000) := sin_encl2 _ (9593/2048) (iadd (-156690653/156250000) (-9899063933/10000000000) (imul_py (-9995993851/10000000000) (-4965635937/5000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-32207941/10000000000) (32207941/10000000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-502236197/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (60550087/1000000000) := imul_px (-502236197/5000000000) (60550087/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-7091011163/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2474765393/5000000000) := imul_px (-7091011163/10000000000) (-2474765393/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (4497763803/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1060550087/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-7091011163/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2474765393/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3r : (115903596454387279/16000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (486685243880366557/64000000000000000) := imul_nn (115903596454387279/16000000000000000) (486685243880366557/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (251865/262144) (346407/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2337/2048) (47271/262144) (by norm_num) hx3
  have hc3r : (2458770209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (232206137/400000000) := cos_encl2 _ (2337/2048) (isub (2458770209/10000000000) (232206137/400000000) (imul_nn (2049048413/5000000000) (520728351/1250000000) pt6.1 hd3.1 (by norm_num)) (imul_px (-1639326617/10000000000) (1639326617/10000000000) pt6.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1638394409/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1968435839/2000000000) := sin_encl2 _ (2337/2048) (iadd (1638394409/2000000000) (1968435839/2000000000) (imul_nn (8943172909/10000000000) (9090978331/10000000000) pt6.2 hd3.1 (by norm_num)) (imul_px (-23475027/312500000) (23475027/312500000) pt6.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2458770209/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (232206137/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1638394409/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1968435839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (819589727/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3351607871/10000000000) := imul_nn (819589727/10000000000) (3351607871/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2730656209/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2841193233/5000000000) := imul_nn (2730656209/10000000000) (2841193233/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9815117333/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (13957108741/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2180177477/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1145087/15625000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp10 rp11 h1 h2
  have hx4r : (146254055098050069/16000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (30706420098825277/3200000000000000) := imul_nn (146254055098050069/16000000000000000) (30706420098825277/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 1 (749037/262144) (868371/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (3159/1024) (59667/262144) (by norm_num) hx4
  have hc4r : (-5056399981/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-599782331/625000000) := cos_encl2 _ (3159/1024) (isub (-5056399981/5000000000) (-599782331/625000000) (imul_py (-9983968529/10000000000) (-9725348729/10000000000) pt9.1 hd4.1 (by norm_num)) (imul_px (-128831433/10000000000) (128831433/10000000000) pt9.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1721113733/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2838480969/10000000000) := sin_encl2 _ (3159/1024) (iadd (-1721113733/10000000000) (2838480969/10000000000) (imul_nn (551352737/10000000000) (566014499/10000000000) pt9.2 hd4.1 (by norm_num)) (imul_nx (-227246647/1000000000) (227246647/1000000000) pt9.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-5056399981/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-599782331/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1721113733/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2838480969/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-5056401187/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-119956409/500000000) := imul_px (-5056401187/10000000000) (-119956409/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-53784817/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1419240823/10000000000) := imul_px (-53784817/625000000) (1419240823/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2379358073/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11557980561/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2610456013/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2152096503/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-5778990281/10000000000) (0) hM hS4 (by norm_num)
  have e2 := imul_px (-3613850043/1000000000) (7448271491/5000000000) hT hI4 (by norm_num)
  have e3 := icmul (-5056401187/2500000000) (-119956409/125000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-62143095459/10000000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2650015131/5000000000) := iadd (-62143095459/10000000000) (2650015131/5000000000) (iadd (-41917490711/10000000000) (7448271491/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (31377784587/10000000000) (10000362087/1250000000) hT hS4 (by norm_num)
  have f2 := imul_nx (-269012063/2500000000) (2610456013/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (-53784817/156250000) (1419240823/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (11545182641/5000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (21130293309/2500000000) := isub (11545182641/5000000000) (21130293309/2500000000) (isub (14383664287/5000000000) (20269736237/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (1264100297/5000000000) hM hr4 (by norm_num)
  have u2 := imul_px (-5956668483/10000000000) (2455951893/2500000000) hT hi4 (by norm_num)
  have hY := iadd (-5956668483/10000000000) (6176004083/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34999776967/10000000000) (-3954812859/2500000000) hT hr4 (by norm_num)
  have v2 := imul_nx (-177405103/2500000000) (53784817/1250000000) hM hi4 (by norm_num)
  have hYI := isub (-35430055503/10000000000) (-944351939/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-484123535157/10000000000) (-44521/1024) hm hsq (by norm_num)
  have hwi := imul_nn (0) (443/64) hT h2s (by norm_num)
  have g1 := imul_nx (104308189161/10000000000) (244792281783/10000000000) hw hr4 (by norm_num)
  have g2 := imul_px (-5956668483/10000000000) (2455951893/2500000000) hwi hi4 (by norm_num)
  have hZ := iadd (49175760339/5000000000) (50923217871/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-34999776967/10000000000) (0) hwi hr4 (by norm_num)
  have g4 := imul_nx (-68708788447/10000000000) (41661593191/10000000000) hw hi4 (by norm_num)
  have hZI := isub (-38330685079/5000000000) (68708788447/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-8283763691/1250000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (6791433183/5000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5809613783/2000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (103667634081/10000000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_zero
  have hdI : (5809613783/2000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (1/2) (1) (443/64) (4194305/8388608) (0) (5809613783/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (443/64) ≤ t) (h4 : t ≤ (29/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (443/64) ≤ t ∧ t ≤ (29/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (5030939/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5269477/1048576) := imul_nn (5030939/1048576) (5269477/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (10059/2048) (119269/1048576) (by norm_num) hx2
  have hc2 : (212856513/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (309410491/1000000000) := cos_encl2 _ (10059/2048) (isub (212856513/2500000000) (309410491/1000000000) (imul_nn (1966364039/10000000000) (1979166923/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_nx (-1114937987/10000000000) (1114937987/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-10027306377/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-237841547/250000000) := sin_encl2 _ (10059/2048) (iadd (-10027306377/10000000000) (-237841547/250000000) (imul_py (-1960437689/2000000000) (-2434694953/2500000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-56279483/2500000000) (56279483/2500000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (106428231/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (54696577/250000000) := imul_nn (106428231/2500000000) (54696577/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-886297251/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-951365961/2000000000) := imul_px (-886297251/1250000000) (-951365961/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (2606428231/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (304696577/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-886297251/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-951365961/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3r : (243342621939779927/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31859756371400971/4000000000000000) := imul_nn (243342621939779927/32000000000000000) (31859756371400971/4000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 1 (1385351/1048576) (1763449/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (3075/2048) (189049/1048576) (by norm_num) hx3
  have hc3r : (-22341597/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (311417481/1250000000) := cos_encl2 _ (3075/2048) (isub (-22341597/200000000) (311417481/1250000000) (imul_nn (681500477/10000000000) (692759521/10000000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-1798580327/10000000000) (1798580327/10000000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9688942843/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (10100873783/10000000000) := sin_encl2 _ (3075/2048) (iadd (9688942843/10000000000) (10100873783/10000000000) (imul_nn (1226730159/1250000000) (4987987677/5000000000) pt13.2 hd3.1 (by norm_num)) (imul_px (-124898429/10000000000) (124898429/10000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-22341597/200000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (311417481/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9688942843/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10100873783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-644946541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (179797019/1250000000) := imul_px (-644946541/10000000000) (179797019/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1614823133/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (58317439/100000000) := imul_nn (1614823133/5000000000) (58317439/100000000) hp3 hs3 (by norm_num)
  have hS3 : (9780766383/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (53227497/39062500) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1930365871/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (214982819/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-53227497/78125000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-2799030513/1000000000) (7793127189/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (-1934839623/10000000000) (539391057/1250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-36738264369/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2421651129/2000000000) := iadd (-36738264369/10000000000) (2421651129/2000000000) (iadd (-17401712373/5000000000) (7793127189/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (67701242307/10000000000) (1543597413/156250000) hT hS3 (by norm_num)
  have f2 := imul_nx (-67182131/1250000000) (1930365871/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (4844469399/5000000000) (174952317/100000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (754306949/156250000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (44819376341/5000000000) := isub (754306949/156250000) (44819376341/5000000000) (isub (16442719109/2500000000) (2483192287/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-179797019/2500000000) (322473271/10000000000) hM hr3 (by norm_num)
  have u2 := imul_nn (22355207747/10000000000) (1691205731/400000000) hT hi3 (by norm_num)
  have hY := iadd (21636019671/10000000000) (21301308273/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4675862423/10000000000) (5214113551/5000000000) hT hr3 (by norm_num)
  have v2 := imul_py (-58317439/200000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-4675862423/10000000000) (3336024763/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-849/16) (-119780883789/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (29/4) hT h2s (by norm_num)
  have g1 := imul_nx (-38161917283/5000000000) (4277809479/1250000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (1691205731/400000000) hwi hi3 (by norm_num)
  have hZ := iadd (-38161917283/5000000000) (76502619107/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4675862423/10000000000) (5214113551/5000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-154723455347/5000000000) (-77369976813/5000000000) hw hi3 (by norm_num)
  have hZI := isub (150064091203/10000000000) (79968784449/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-30079839579/5000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (3415318563/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (45772042187/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (100862104389/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (45772042187/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (29/4) (9686333/16777216) (0) (45772042187/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

end RB2_G3s_c8
end EM



namespace EM
namespace RB2_G3_c3

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb4 : (693147180559479/500000000000000) ≤ Real.log (((4:ℕ)):ℝ) ∧ Real.log (((4:ℕ)):ℝ) ≤ (69314718056039/50000000000000) :=
  log_next 3 (by norm_num) 40 (549306144333589/500000000000000) (1098612288668999/1000000000000000) (693147180559479/500000000000000) (69314718056039/50000000000000) logb3.1 logb3.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((972227257/2500000000) ≤ Real.cos (10469/2048) ∧ Real.cos (10469/2048) ≤ (3888909029/10000000000)) ∧ ((-9212838139/10000000000) ≤ Real.sin (10469/2048) ∧ Real.sin (10469/2048) ≤ (-4606419069/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 2 2 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 1 2 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-2455326721/10000000000) ≤ Real.cos (16593/2048) ∧ Real.cos (16593/2048) ≤ (-479556/1953125)) ∧ ((4846941579/5000000000) ≤ Real.sin (16593/2048) ∧ Real.sin (16593/2048) ≤ (9693883159/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 2 2 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 1 2 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1083919493/2000000000) ≤ Real.cos (1353/256) ∧ Real.cos (1353/256) ≤ (2709798733/5000000000)) ∧ ((-4202022231/5000000000) ≤ Real.sin (1353/256) ∧ Real.sin (1353/256) ≤ (-8404044461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt7 : ((-2497283287/5000000000) ≤ Real.cos (4289/512) ∧ Real.cos (4289/512) ≤ (-1248641643/2500000000)) ∧ ((2165847189/2500000000) ≤ Real.sin (4289/512) ∧ Real.sin (4289/512) ≤ (8663388757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt8 : ((1696963051/2500000000) ≤ Real.cos (11179/2048) ∧ Real.cos (11179/2048) ≤ (1357570441/2000000000)) ∧ ((-1835842151/2500000000) ≤ Real.sin (11179/2048) ∧ Real.sin (11179/2048) ≤ (-7343368603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt9 : ((-7155321391/10000000000) ≤ Real.cos (8859/1024) ∧ Real.cos (8859/1024) ≤ (-1788830347/2500000000)) ∧ ((6985798151/10000000000) ≤ Real.sin (8859/1024) ∧ Real.sin (8859/1024) ≤ (6985798153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((3976332269/5000000000) ≤ Real.cos (5767/1024) ∧ Real.cos (5767/1024) ≤ (7952664539/10000000000)) ∧ ((-3031300329/5000000000) ≤ Real.sin (5767/1024) ∧ Real.sin (5767/1024) ≤ (-6062600657/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((-2195741707/2500000000) ≤ Real.cos (18281/2048) ∧ Real.cos (18281/2048) ≤ (-4391483411/5000000000)) ∧ ((1195290073/2500000000) ≤ Real.sin (18281/2048) ∧ Real.sin (18281/2048) ≤ (2390580149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((1775824649/2000000000) ≤ Real.cos (11889/2048) ∧ Real.cos (11889/2048) ≤ (4439561623/5000000000)) ∧ ((-287507951/625000000) ≤ Real.sin (11889/2048) ∧ Real.sin (11889/2048) ≤ (-920025443/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((-9749957611/10000000000) ≤ Real.cos (18843/2048) ∧ Real.cos (18843/2048) ≤ (-9749957593/10000000000)) ∧ ((27777933/125000000) ≤ Real.sin (18843/2048) ∧ Real.sin (18843/2048) ≤ (2222234659/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((9762791771/10000000000) ≤ Real.cos (12421/2048) ∧ Real.cos (12421/2048) ≤ (2440697943/2500000000)) ∧ ((-2165155149/10000000000) ≤ Real.sin (12421/2048) ∧ Real.sin (12421/2048) ≤ (-541288787/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((-9823771911/10000000000) ≤ Real.cos (19687/2048) ∧ Real.cos (19687/2048) ≤ (-9823771809/10000000000)) ∧ ((-1869092593/10000000000) ≤ Real.sin (19687/2048) ∧ Real.sin (19687/2048) ≤ (-1869092491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((4530805663/5000000000) ≤ Real.cos (12421/1024) ∧ Real.cos (12421/1024) ≤ (9062719683/10000000000)) ∧ ((-845644343/2000000000) ≤ Real.sin (12421/1024) ∧ Real.sin (12421/1024) ≤ (-4227113359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp17 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 2 2 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 1 2 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt19 : ((1937038/1953125) ≤ Real.cos (13131/2048) ∧ Real.cos (13131/2048) ≤ (9917634561/10000000000)) ∧ ((640414851/5000000000) ≤ Real.sin (13131/2048) ∧ Real.sin (13131/2048) ≤ (1280829703/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt20 : ((-740265391/1000000000) ≤ Real.cos (5203/512) ∧ Real.cos (5203/512) ≤ (-462665811/625000000)) ∧ ((-1344629797/2000000000) ≤ Real.sin (5203/512) ∧ Real.sin (5203/512) ≤ (-6723148051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt21 : ((604027459/625000000) ≤ Real.cos (13131/1024) ∧ Real.cos (13131/1024) ≤ (9674680023/10000000000)) ∧ ((1267353201/5000000000) ≤ Real.sin (13131/1024) ∧ Real.sin (13131/1024) ≤ (2544947081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((9255913659/10000000000) ≤ Real.cos (13663/2048) ∧ Real.cos (13663/2048) ≤ (462795683/500000000)) ∧ ((3785242703/10000000000) ≤ Real.sin (13663/2048) ∧ Real.sin (13663/2048) ≤ (236577669/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((-817996281/2000000000) ≤ Real.cos (2707/256) ∧ Real.cos (2707/256) ≤ (-408997683/1000000000)) ∧ ((-1825071247/2000000000) ≤ Real.sin (2707/256) ∧ Real.sin (2707/256) ≤ (-456267583/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((4232177057/5000000000) ≤ Real.cos (7009/1024) ∧ Real.cos (7009/1024) ≤ (1692870823/2000000000)) ∧ ((5324914029/10000000000) ≤ Real.sin (7009/1024) ∧ Real.sin (7009/1024) ≤ (532491403/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-183017741/1250000000) ≤ Real.cos (11109/1024) ∧ Real.cos (11109/1024) ≤ (-73206459/500000000)) ∧ ((-9892242293/10000000000) ≤ Real.sin (11109/1024) ∧ Real.sin (11109/1024) ≤ (-1236528693/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (29/4) ≤ t) (h4 : t ≤ (15/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (29/4) ≤ t ∧ t ≤ (15/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1317281/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1362783/262144) := imul_nn (1317281/262144) (1362783/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (10469/2048) (22751/262144) (by norm_num) hx2
  have hc2 : (3074697599/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4688474461/10000000000) := cos_encl2 _ (10469/2048) (isub (3074697599/10000000000) (4688474461/10000000000) (imul_nn (3874263031/10000000000) (3888909029/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-99945679/1250000000) (99945679/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-9550349467/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2210157599/2500000000) := sin_encl2 _ (10469/2048) (iadd (-9550349467/10000000000) (-2210157599/2500000000) (imul_py (-9212838139/10000000000) (-2294535431/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_px (-10547229/312500000) (10547229/312500000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (96084277/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3315252867/10000000000) := imul_nn (96084277/625000000) (3315252867/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-6753118463/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-138134817/312500000) := imul_px (-6753118463/10000000000) (-138134817/312500000) hp2 hs2 (by norm_num)
  have hS2 : (721084277/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (13315252867/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6753118463/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-138134817/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (8351393/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (8639839/1048576) := imul_nn (8351393/1048576) (8639839/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (16593/2048) (144223/1048576) (by norm_num) hx3
  have hc3 : (-1894320289/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-137348531/1250000000) := cos_encl2 _ (16593/2048) (isub (-1894320289/5000000000) (-137348531/1250000000) (imul_py (-2455326721/10000000000) (-486420421/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1333313857/10000000000) (1333313857/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (9264479997/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2006318629/2000000000) := sin_encl2 _ (16593/2048) (iadd (9264479997/10000000000) (2006318629/2000000000) (imul_nn (9602189983/10000000000) (9693883159/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-168854993/5000000000) (168854993/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-136710831/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-91565649/2500000000) := imul_px (-136710831/625000000) (-91565649/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (308815871/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5791744693/10000000000) := imul_nn (308815871/1000000000) (5791744693/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (292186723/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12948990271/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3664959753/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1371430549/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-202327973/312500000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-6871799537/2500000000) (5142864559/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (-410132493/625000000) (-274696947/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-10130953293/2500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (918694133/1000000000) := iadd (-10130953293/2500000000) (918694133/1000000000) (iadd (-8490423321/2500000000) (5142864559/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8473414967/1250000000) (97117427033/10000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-27428611/400000000) (1832479877/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (926447613/1000000000) (17375234079/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2428980289/500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (44269333089/5000000000) := isub (2428980289/500000000) (44269333089/5000000000) (isub (65954839859/10000000000) (24450785577/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (136710831/1250000000) hM hr3 (by norm_num)
  have u2 := imul_nn (22389150647/10000000000) (21719042599/5000000000) hT hi3 (by norm_num)
  have hY := iadd (22389150647/10000000000) (22265885923/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-410132493/250000000) (-2655403821/10000000000) hT hr3 (by norm_num)
  have v2 := imul_py (-2895872347/10000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-410132493/250000000) (120234263/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-227/4) (-841/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (15/2) hT h2s (by norm_num)
  have g1 := imul_nx (9625838851/5000000000) (31033358637/2500000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (21719042599/5000000000) hwi hi3 (by norm_num)
  have hZ := iadd (9625838851/5000000000) (83785759873/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-410132493/250000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_py (-10271297229/312500000) (-81160671097/5000000000) hw hi3 (by norm_num)
  have hZI := isub (72958021237/5000000000) (10271297229/312500000) g3 g4 (by norm_num)
  have hPR2 : (-6225493027/1000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (529426089/2000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (52512594919/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (5293567901/500000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (52512594919/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (15/2) (9686333/16777216) (0) (52512594919/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (15/2) ≤ t) (h4 : t ≤ (31/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (15/2) ≤ t ∧ t ≤ (31/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1362735/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1408209/262144) := imul_nn (1362735/262144) (1408209/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (1353/256) (22737/262144) (by norm_num) hx2
  have hc2 : (934057797/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1229704069/2000000000) := cos_encl2 _ (1353/256) (isub (934057797/2000000000) (1229704069/2000000000) (imul_nn (674901483/1250000000) (2709798733/5000000000) pt6.1 hd2.1 (by norm_num)) (imul_nx (-728922879/10000000000) (728922879/10000000000) pt6.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-2218528003/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-7902365431/10000000000) := sin_encl2 _ (1353/256) (iadd (-2218528003/2500000000) (-7902365431/10000000000) (imul_py (-4202022231/5000000000) (-8372432981/10000000000) pt6.2 hd2.1 (by norm_num)) (imul_px (-9401351/200000000) (9401351/200000000) pt6.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (467028787/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (271728841/625000000) := imul_nn (467028787/2000000000) (271728841/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-6274946261/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3951181773/10000000000) := imul_px (-6274946261/10000000000) (-3951181773/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2467028787/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (896728841/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6274946261/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3951181773/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (4319919/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4463953/524288) := imul_nn (4319919/524288) (4463953/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (4289/512) (72017/524288) (by norm_num) hx3
  have hc3 : (-6184582879/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1878715527/5000000000) := cos_encl2 _ (4289/512) (isub (-6184582879/10000000000) (-1878715527/5000000000) (imul_py (-2497283287/5000000000) (-4947447359/10000000000) pt7.1 hd3.1 (by norm_num)) (imul_px (-238003261/2000000000) (238003261/2000000000) pt7.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3947798119/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4674725023/5000000000) := sin_encl2 _ (4289/512) (iadd (3947798119/5000000000) (4674725023/5000000000) (imul_nn (8581657527/10000000000) (8663388757/10000000000) pt7.2 hd3.1 (by norm_num)) (imul_nx (-686061289/10000000000) (686061289/10000000000) pt7.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-223166977/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-250495299/2000000000) := imul_px (-223166977/625000000) (-250495299/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1315932157/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1349477269/2500000000) := imul_nn (1315932157/5000000000) (1349477269/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (8764472303/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (13095184961/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3643081947/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1446727303/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-6547592481/10000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-2823388509/1000000000) (11212136599/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (-669500931/625000000) (-751485897/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-45493492467/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (3727353557/5000000000) := iadd (-45493492467/10000000000) (3727353557/5000000000) (iadd (-34781477571/10000000000) (11212136599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (513543299/78125000) (12685960431/1250000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-180840913/2500000000) (910770487/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (3947796471/5000000000) (4048431807/2500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (4771827407/1000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (47157727079/5000000000) := isub (4771827407/1000000000) (47157727079/5000000000) (isub (31956000649/5000000000) (1022110471/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (223166977/1250000000) hM hr3 (by norm_num)
  have u2 := imul_nn (3947796471/2000000000) (41833795339/10000000000) hT hi3 (by norm_num)
  have hY := iadd (3947796471/2000000000) (8723826231/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6918176287/2500000000) (-587098357/625000000) hT hr3 (by norm_num)
  have v2 := imul_py (-1349477269/5000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-6918176287/2500000000) (-3347309587/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-969/16) (-225/4) hm hsq (by norm_num)
  have hwi := imul_nn (0) (31/4) hT h2s (by norm_num)
  have g1 := imul_nx (70451802843/10000000000) (216248800713/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (41833795339/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (70451802843/10000000000) (64520649013/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6918176287/2500000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_py (-5107982319/156250000) (-74021183831/5000000000) hw hi3 (by norm_num)
  have hZI := isub (60184831257/5000000000) (5107982319/156250000) g3 g4 (by norm_num)
  have hPR2 : (-32673031761/5000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (4754176939/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (54409185393/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (29308166047/2500000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (54409185393/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (31/4) (9686333/16777216) (0) (54409185393/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (31/4) ≤ t) (h4 : t ≤ (8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (31/4) ≤ t ∧ t ≤ (8) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1408189/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1453635/262144) := imul_nn (1408189/262144) (1453635/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (11179/2048) (22723/262144) (by norm_num) hx2
  have hc2 : (6125818177/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (7424385427/10000000000) := cos_encl2 _ (11179/2048) (isub (6125818177/10000000000) (7424385427/10000000000) (imul_nn (6762351399/10000000000) (1357570441/2000000000) pt8.1 hd2.1 (by norm_num)) (imul_nx (-318266611/5000000000) (318266611/5000000000) pt8.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-3965874453/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1681850129/2500000000) := sin_encl2 _ (11179/2048) (iadd (-3965874453/5000000000) (-1681850129/2500000000) (imul_py (-1835842151/2500000000) (-3657890409/5000000000) pt8.2 hd2.1 (by norm_num)) (imul_px (-294190151/5000000000) (294190151/5000000000) pt8.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (1531454179/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (131245863/250000000) := imul_nn (1531454179/5000000000) (131245863/250000000) hp2 hc2 (by norm_num)
  have hi2 : (-5608594761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-13139451/39062500) := imul_px (-5608594761/10000000000) (-13139451/39062500) hp2 hs2 (by norm_num)
  have hS2 : (6531454179/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (381245863/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5608594761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-13139451/39062500) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (2231851/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2303957/262144) := imul_nn (2231851/262144) (2303957/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (8859/1024) (36053/262144) (by norm_num) hx3
  have hc3 : (-8116087157/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1225376939/2000000000) := cos_encl2 _ (8859/1024) (isub (-8116087157/10000000000) (-1225376939/2000000000) (imul_py (-7155321391/10000000000) (-7087650461/10000000000) pt9.1 hd3.1 (by norm_num)) (imul_px (-480382883/5000000000) (480382883/5000000000) pt9.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1483912491/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7969878667/10000000000) := sin_encl2 _ (8859/1024) (iadd (1483912491/2500000000) (7969878667/10000000000) (imul_nn (3459865239/5000000000) (6985798153/10000000000) pt9.2 hd3.1 (by norm_num)) (imul_nx (-492040257/5000000000) (492040257/5000000000) pt9.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-4685826473/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1021147023/5000000000) := imul_px (-4685826473/10000000000) (-1021147023/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (989274581/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4601412937/10000000000) := imul_nn (989274581/5000000000) (4601412937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1675416377/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6603770237/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3630045599/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1237713481/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-6603770237/10000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-3630045599/1250000000) (1237713481/1250000000) hT hI3 (by norm_num)
  have e3 := icmul (-14057479419/10000000000) (-3063441069/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-3106350903/625000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (377482571/1000000000) := iadd (-3106350903/625000000) (377482571/1000000000) (iadd (-35644135029/10000000000) (1237713481/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2028824519/312500000) (6603770237/625000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-618856741/10000000000) (4537557/25000000) hM hI3 (by norm_num)
  have f3 := icmul (2967823743/5000000000) (13804238811/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (49303122997/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (100343533047/10000000000) := isub (49303122997/10000000000) (100343533047/10000000000) (isub (3944210113/625000000) (106279180533/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (2342913237/10000000000) hM hr3 (by norm_num)
  have u2 := imul_nn (3066751201/2000000000) (4601412937/1250000000) hT hi3 (by norm_num)
  have hY := iadd (3066751201/2000000000) (39154216733/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4685826473/1250000000) (-1978472357/1250000000) hT hr3 (by norm_num)
  have v2 := imul_py (-2300706469/10000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-4685826473/1250000000) (-13527072387/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-129/2) (-961/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (8) hT h2s (by norm_num)
  have g1 := imul_nx (122665286137/10000000000) (302235807509/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (4601412937/1250000000) hwi hi3 (by norm_num)
  have hZ := iadd (122665286137/10000000000) (67809422201/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4685826473/1250000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_py (-296791134437/10000000000) (-59418304521/5000000000) hw hi3 (by norm_num)
  have hZI := isub (40674998629/5000000000) (296791134437/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-16467838439/2500000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (2762961507/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7290797667/1250000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (63665518559/5000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (7290797667/1250000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (8) (9686333/16777216) (0) (7290797667/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (8) ≤ t) (h4 : t ≤ (33/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (8) ≤ t ∧ t ≤ (33/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (5814539/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5996277/1048576) := imul_nn (5814539/1048576) (5996277/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5767/1024) (90869/1048576) (by norm_num) hx2
  have hc2 : (1849355331/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4239023033/5000000000) := cos_encl2 _ (5767/1024) (isub (1849355331/2500000000) (4239023033/5000000000) (imul_nn (7922802851/10000000000) (7952664539/10000000000) pt10.1 hd2.1 (by norm_num)) (imul_nx (-525381527/10000000000) (525381527/10000000000) pt10.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-3375887023/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1337665659/2500000000) := sin_encl2 _ (5767/1024) (iadd (-3375887023/5000000000) (-1337665659/2500000000) (imul_py (-3031300329/5000000000) (-754979503/1250000000) pt10.2 hd2.1 (by norm_num)) (imul_px (-172293347/2500000000) (172293347/2500000000) pt10.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (184935489/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2997442639/5000000000) := imul_nn (184935489/500000000) (2997442639/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-4774226339/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-66883267/250000000) := imul_px (-4774226339/10000000000) (-66883267/250000000) hp2 hs2 (by norm_num)
  have hS2 : (684935489/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (7997442639/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4774226339/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-66883267/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (9215827/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (9503917/1048576) := imul_nn (9215827/1048576) (9503917/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (18281/2048) (144045/1048576) (by norm_num) hx3
  have hc3 : (-4719882231/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1005412149/1250000000) := cos_encl2 _ (18281/2048) (isub (-4719882231/5000000000) (-1005412149/1250000000) (imul_py (-2195741707/2500000000) (-4350047413/5000000000) pt11.1 hd3.1 (by norm_num)) (imul_px (-328398817/5000000000) (328398817/5000000000) pt11.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (220594601/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2993847083/5000000000) := sin_encl2 _ (18281/2048) (iadd (220594601/625000000) (2993847083/5000000000) (imul_nn (1184011871/2500000000) (2390580149/5000000000) pt11.2 hd3.1 (by norm_num)) (imul_nx (-301633467/2500000000) (301633467/2500000000) pt11.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-340628259/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-536219589/2000000000) := imul_px (-340628259/625000000) (-536219589/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1176504047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (432124731/1250000000) := imul_nn (1176504047/10000000000) (432124731/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (2062164409/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (13313787333/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-899430573/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (24427099/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-6656893667/10000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-29681208909/10000000000) (806094267/1250000000) hT hI3 (by norm_num)
  have e3 := icmul (-1021884777/625000000) (-1608658767/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-823254047/156250000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-1594539699/10000000000) := iadd (-823254047/156250000) (-1594539699/10000000000) (iadd (-2271131411/625000000) (806094267/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2062164409/312500000) (54919372749/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-24427099/625000000) (899430573/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (3529512141/10000000000) (1296374193/1250000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (26909703199/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (106700066941/10000000000) := isub (26909703199/5000000000) (106700066941/10000000000) (isub (32095199971/5000000000) (55114789541/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (340628259/1250000000) hM hr3 (by norm_num)
  have u2 := imul_nn (1176504047/1250000000) (14260116123/5000000000) hT hi3 (by norm_num)
  have hY := iadd (1176504047/1250000000) (15622629159/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11240732547/2500000000) (-536219589/250000000) hT hr3 (by norm_num)
  have v2 := imul_py (-432124731/2500000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-11240732547/2500000000) (-4930071159/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1097/16) (-64) hm hsq (by norm_num)
  have hwi := imul_nn (0) (33/4) hT h2s (by norm_num)
  have g1 := imul_nx (536219589/31250000) (373669200123/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (14260116123/5000000000) hwi hi3 (by norm_num)
  have hZ := iadd (536219589/31250000) (402189432369/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-11240732547/2500000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_py (-118510207477/5000000000) (-1176504047/156250000) hw hi3 (by norm_num)
  have hZI := isub (1516666441/500000000) (118510207477/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-63544491821/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (487137279/1000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (64522141183/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (135765432451/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (64522141183/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (33/4) (9686333/16777216) (0) (64522141183/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (33/4) ≤ t) (h4 : t ≤ (17/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (33/4) ≤ t ∧ t ≤ (17/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (1499061/262144) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1544523/262144) := imul_nn (1499061/262144) (1544523/262144) hT hL2 (by norm_num)
  have hd2 := dtrig _ (11889/2048) (22731/262144) (by norm_num) hx2
  have hc2 : (8446856703/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (4639004471/5000000000) := cos_encl2 _ (11889/2048) (isub (8446856703/10000000000) (4639004471/5000000000) (imul_nn (8845742399/10000000000) (4439561623/5000000000) pt12.1 hd2.1 (by norm_num)) (imul_nx (-6232589/156250000) (6232589/156250000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-5370052717/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3812907649/10000000000) := sin_encl2 _ (11889/2048) (iadd (-5370052717/10000000000) (-3812907649/10000000000) (imul_py (-287507951/625000000) (-91656663/200000000) pt12.2 hd2.1 (by norm_num)) (imul_px (-769925501/10000000000) (769925501/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (263964209/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (3280272293/5000000000) := imul_nn (263964209/625000000) (3280272293/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3797201587/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1906453369/10000000000) := imul_px (-3797201587/10000000000) (-1906453369/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (888964209/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8280272293/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3797201587/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1906453369/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (4751707/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4895909/524288) := imul_nn (4751707/524288) (4895909/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (18843/2048) (72101/524288) (by norm_num) hx3
  have hc3 : (-10055563197/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4676077643/5000000000) := cos_encl2 _ (18843/2048) (isub (-10055563197/10000000000) (-4676077643/5000000000) (imul_py (-9749957611/10000000000) (-1207220109/1250000000) pt13.1 hd3.1 (by norm_num)) (imul_px (-152802793/5000000000) (152802793/5000000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1344359/15625000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (445383229/1250000000) := sin_encl2 _ (18843/2048) (iadd (1344359/15625000) (445383229/1250000000) (imul_nn (2201220933/10000000000) (2222234659/10000000000) pt13.2 hd3.1 (by norm_num)) (imul_nx (-1340831173/10000000000) (1340831173/10000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-5805583813/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1558691897/5000000000) := imul_px (-5805583813/10000000000) (-1558691897/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (286796467/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1028568809/5000000000) := imul_nn (286796467/10000000000) (1028568809/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8417843531/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1680395099/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-685626/1953125) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (150684249/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1680395099/2500000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-5827821/1953125) (1280816117/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (-17416751439/10000000000) (-4676075691/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-10795355071/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-1614267053/2000000000) := iadd (-10795355071/2000000000) (-1614267053/2000000000) (iadd (-9140005979/2500000000) (1280816117/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6944720913/1000000000) (28566716683/2500000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-602737/80000000) (342813/1953125) hM hI3 (by norm_num)
  have f3 := icmul (860389401/10000000000) (3085706427/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (15380148429/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (1773153429/156250000) := isub (15380148429/2500000000) (1773153429/156250000) (isub (6769200657/1000000000) (114342208857/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (2902791907/10000000000) hM hr3 (by norm_num)
  have u2 := imul_nn (591517713/2500000000) (17485669753/10000000000) hT hi3 (by norm_num)
  have hY := iadd (591517713/2500000000) (1019423083/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-49347462411/10000000000) (-257184163/100000000) hT hr3 (by norm_num)
  have v2 := imul_py (-1028568809/10000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-49347462411/10000000000) (-24689847491/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-291/4) (-1089/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (17/2) hT h2s (by norm_num)
  have g1 := imul_nx (212176934479/10000000000) (105589055599/2500000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (17485669753/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (212176934479/10000000000) (439841892149/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-49347462411/10000000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_py (-14965676171/1000000000) (-3904016907/2000000000) hw hi3 (by norm_num)
  have hZI := isub (-7456844469/2500000000) (14965676171/1000000000) g3 g4 (by norm_num)
  have hPR2 : (-1165544049/200000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (2963459647/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (36518489593/5000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (35578170733/2500000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (36518489593/5000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (17/2) (9686333/16777216) (0) (36518489593/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (17/2) ≤ t) (h4 : t ≤ (9)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (17/2) ≤ t ∧ t ≤ (9) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (3088873/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3270679/524288) := imul_nn (3088873/524288) (3270679/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (12421/2048) (90903/524288) (by norm_num) hx2
  have hc2 : (9240645039/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (10138194411/10000000000) := cos_encl2 _ (12421/2048) (isub (9240645039/10000000000) (10138194411/10000000000) (imul_nn (4808023839/5000000000) (2440697943/2500000000) pt14.1 hd2.1 (by norm_num)) (imul_nx (-375402639/10000000000) (375402639/10000000000) pt14.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-1928932117/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-439901711/10000000000) := sin_encl2 _ (12421/2048) (iadd (-1928932117/5000000000) (-439901711/10000000000) (imul_py (-2165155149/10000000000) (-533152699/2500000000) pt14.2 hd2.1 (by norm_num)) (imul_px (-338541817/2000000000) (338541817/2000000000) pt14.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4620321417/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1792196927/2500000000) := imul_nn (4620321417/10000000000) (1792196927/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-681980651/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-219950803/10000000000) := imul_px (-681980651/2500000000) (-219950803/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (14620321417/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4292196927/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-681980651/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-219950803/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (9791681/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (10367807/1048576) := imul_nn (9791681/1048576) (10367807/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (19687/2048) (288063/1048576) (by norm_num) hx3
  have hc3 : (-5168622911/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8939597201/10000000000) := cos_encl2 _ (19687/2048) (isub (-5168622911/5000000000) (-8939597201/10000000000) (imul_py (-9823771911/10000000000) (-1181633889/1250000000) pt15.1 hd3.1 (by norm_num)) (imul_nx (-513473911/10000000000) (513473911/10000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-4567862361/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (90020761/1000000000) := sin_encl2 _ (19687/2048) (iadd (-4567862361/10000000000) (90020761/1000000000) (imul_py (-1869092593/10000000000) (-899281079/5000000000) pt15.2 hd3.1 (by norm_num)) (imul_nx (-337346221/1250000000) (337346221/1250000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-29841067/50000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-297986449/1000000000) := imul_px (-29841067/50000000) (-297986449/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1318628667/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (259867629/5000000000) := imul_px (-1318628667/5000000000) (259867629/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (8652108017/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7094461609/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2682589969/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (59956891/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp17 rp18 h1 h2
  have hx4 : (12355493/1048576) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (13082715/1048576) := imul_nn (12355493/1048576) (13082715/1048576) hT hL4 (by norm_num)
  have hd4 := dtrig _ (12421/1024) (363611/1048576) (by norm_num) hx4
  have hc4 : (7050590073/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1052892521/1000000000) := cos_encl2 _ (12421/1024) (isub (7050590073/10000000000) (1052892521/1000000000) (imul_nn (21291989/25000000) (9062719683/10000000000) pt16.1 hd4.1 (by norm_num)) (imul_nx (-1466205527/10000000000) (1466205527/10000000000) pt16.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (-1474173809/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-103789651/1250000000) := sin_encl2 _ (12421/1024) (iadd (-1474173809/2000000000) (-103789651/1250000000) (imul_py (-845644343/2000000000) (-1986482269/5000000000) pt16.2 hd4.1 (by norm_num)) (imul_px (-314264733/1000000000) (314264733/1000000000) pt16.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (1762646677/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (5264463861/10000000000) := imul_nn (1762646677/10000000000) (5264463861/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1842717701/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-207579203/10000000000) := imul_px (-1842717701/5000000000) (-207579203/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5207377347/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (19453387079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-452530767/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (23051313/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-486334677/500000000) (0) hM hS4 (by norm_num)
  have e2 := imul_px (-4072776903/500000000) (207461817/2500000000) hT hI4 (by norm_num)
  have e3 := icmul (1762646677/2500000000) (5264463861/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-21032911223/2500000000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (2735962839/1250000000) := iadd (-21032911223/2500000000) (2735962839/1250000000) (iadd (-227955579/25000000) (207461817/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (88525414899/10000000000) (175080483711/10000000000) hT hS4 (by norm_num)
  have f2 := imul_nx (-23051313/5000000000) (452530767/1000000000) hM hI4 (by norm_num)
  have f3 := icmul (-1842717701/1250000000) (-207579203/2500000000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (84830424041/10000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (37973665589/2000000000) := isub (84830424041/10000000000) (37973665589/2000000000) (isub (84000107229/10000000000) (175126586337/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2632231931/10000000000) (0) hM hr4 (by norm_num)
  have u2 := imul_px (-16584459309/5000000000) (-70576929/400000000) hT hi4 (by norm_num)
  have hY := iadd (-35801150549/10000000000) (-70576929/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7491248377/5000000000) (47380174749/10000000000) hT hr4 (by norm_num)
  have v2 := imul_nx (0) (1842717701/10000000000) hM hi4 (by norm_num)
  have hYI := isub (13139779053/10000000000) (47380174749/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-163/2) (-289/4) hm hsq (by norm_num)
  have hwi := imul_nn (0) (9) hT h2s (by norm_num)
  have g1 := imul_py (-3351982849/78125000) (-127351222413/10000000000) hw hr4 (by norm_num)
  have g2 := imul_px (-16584459309/5000000000) (0) hwi hi4 (by norm_num)
  have hZ := iadd (-46222272329/1000000000) (-127351222413/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (47380174749/10000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (1874699677/1250000000) (300362985263/10000000000) hw hi4 (by norm_num)
  have hZI := isub (-300362985263/10000000000) (32382577333/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-92879073349/10000000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (37135127521/10000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (54882774473/10000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (183973075447/10000000000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_zero
  have hdI : (54882774473/10000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (1/2) (1) (9) (4194305/8388608) (0) (54882774473/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (9) ≤ t) (h4 : t ≤ (19/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (9) ≤ t ∧ t ≤ (19/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (6541357/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (6904787/1048576) := imul_nn (6541357/1048576) (6904787/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13131/2048) (181715/1048576) (by norm_num) hx2
  have hc2 : (9546748371/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (2027919683/2000000000) := cos_encl2 _ (13131/2048) (isub (9546748371/10000000000) (2027919683/2000000000) (imul_nn (390748489/400000000) (9917634561/10000000000) pt19.1 hd2.1 (by norm_num)) (imul_px (-110981927/5000000000) (110981927/5000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-114274683/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (299952531/1000000000) := sin_encl2 _ (13131/2048) (iadd (-114274683/2500000000) (299952531/1000000000) (imul_nn (403711/3200000) (1280829703/10000000000) pt19.2 hd2.1 (by norm_num)) (imul_px (-1718695607/10000000000) (1718695607/10000000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (4773373047/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (7169780489/10000000000) := imul_nn (4773373047/10000000000) (7169780489/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-32321769/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (530246297/2500000000) := imul_px (-32321769/1000000000) (530246297/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (14773373047/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (17169780489/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-32321769/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (530246297/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (2591923/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (2735949/262144) := imul_nn (2591923/262144) (2735949/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (5203/512) (72013/262144) (by norm_num) hx3
  have hc3 : (-4624777669/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1319108317/2500000000) := cos_encl2 _ (5203/512) (isub (-4624777669/5000000000) (-1319108317/2500000000) (imul_py (-740265391/1000000000) (-890416837/1250000000) pt20.1 hd3.1 (by norm_num)) (imul_nx (-461725357/2500000000) (461725357/2500000000) pt20.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-136823683/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-17743609/40000000) := sin_encl2 _ (5203/512) (iadd (-136823683/156250000) (-17743609/40000000) (imul_py (-1344629797/2000000000) (-6469468977/10000000000) pt20.2 hd3.1 (by norm_num)) (imul_nx (-2033566727/10000000000) (2033566727/10000000000) pt20.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-5340234823/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-351762071/2000000000) := imul_px (-5340234823/10000000000) (-351762071/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-5055693649/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-739316733/5000000000) := imul_px (-5055693649/10000000000) (-739316733/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (589571139/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (7705485067/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5378911339/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (321175861/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp17 rp18 h1 h2
  have hx4 : (6541357/524288) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (6904787/524288) := imul_nn (6541357/524288) (6904787/524288) hT hL4 (by norm_num)
  have hd4 := dtrig _ (13131/1024) (181715/524288) (by norm_num) hx4
  have hc4 : (8201894809/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1319592881/1250000000) := cos_encl2 _ (13131/1024) (isub (8201894809/10000000000) (1319592881/1250000000) (imul_nn (4541978917/5000000000) (9674680023/10000000000) pt21.1 hd4.1 (by norm_num)) (imul_px (-35282521/400000000) (35282521/400000000) pt21.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4 : (-485360991/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (184316617/312500000) := sin_encl2 _ (13131/1024) (iadd (-485360991/5000000000) (184316617/312500000) (imul_nn (2382462681/10000000000) (2544947081/10000000000) pt21.2 hd4.1 (by norm_num)) (imul_px (-3353184663/10000000000) (3353184663/10000000000) pt21.1 hd4.2 (by norm_num)) (by norm_num))
  have hr4 : (512618181/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (5278372783/10000000000) := imul_nn (512618181/2500000000) (5278372783/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-485361107/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (184316661/625000000) := imul_px (-485361107/10000000000) (184316661/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2870902737/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (20689342917/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (-2932136223/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1795709149/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have e1 := imul_py (-10344671459/10000000000) (0) hM hS4 (by norm_num)
  have e2 := imul_px (-55710588237/10000000000) (34118473831/10000000000) hT hI4 (by norm_num)
  have e3 := icmul (512618181/625000000) (5278372783/2500000000) (((4:ℕ)):ℝ) (by positivity) hr4 (by norm_num)
  have hPR : (-72316711/12500000) ≤ PRe 4 σ t ∧ PRe 4 σ t ≤ (55231964963/10000000000) := iadd (-72316711/12500000) (55231964963/10000000000) (iadd (-4128453731/625000000) (34118473831/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (25838124633/2500000000) (12284297357/625000000) hT hS4 (by norm_num)
  have f2 := imul_nx (-1795709149/10000000000) (2932136223/10000000000) hM hI4 (by norm_num)
  have f3 := icmul (-485361107/2500000000) (184316661/156250000) (((4:ℕ)):ℝ) (by positivity) hi4 (by norm_num)
  have hPI : (17724819201/2000000000) ≤ PIm 4 σ t ∧ PIm 4 σ t ≤ (200285911289/10000000000) := isub (17724819201/2000000000) (200285911289/10000000000) (isub (100420362309/10000000000) (198344466861/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-329898299/1250000000) (0) hM hr4 (by norm_num)
  have u2 := imul_px (-4610930517/10000000000) (3502016559/1250000000) hT hi4 (by norm_num)
  have hY := iadd (-7250116909/10000000000) (3502016559/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4613563629/2500000000) (50144541439/10000000000) hT hr4 (by norm_num)
  have v2 := imul_nx (-184316661/1250000000) (121340277/5000000000) hM hi4 (by norm_num)
  have hYI := isub (9105786981/5000000000) (51619074727/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-363/4) (-81) hm hsq (by norm_num)
  have hwi := imul_nn (0) (19/2) hT h2s (by norm_num)
  have g1 := imul_py (-239506165029/5000000000) (-41522072661/2500000000) hw hr4 (by norm_num)
  have g2 := imul_px (-4610930517/10000000000) (3502016559/1250000000) hwi hi4 (by norm_num)
  have hZ := iadd (-19344930423/400000000) (-34518039543/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (50144541439/10000000000) hwi hr4 (by norm_num)
  have g4 := imul_nx (-66906947943/2500000000) (44046520461/10000000000) hw hi4 (by norm_num)
  have hZI := isub (-44046520461/10000000000) (317772333211/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-5121057477/625000000) ≤ PRe2 4 σ t ∧ PRe2 4 σ t ≤ (55980520123/10000000000) := PRe2_encl 4 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (30948461399/5000000000) ≤ PIm2 4 σ t ∧ PIm2 4 σ t ≤ (31648061/1600000) := PIm2_encl 4 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 4 σ t ^ 2 := sq_lo_zero
  have hdI : (30948461399/5000000000)^2 ≤ PIm2 4 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 4 σ t (1/2) (1) (19/2) (4194305/8388608) (0) (30948461399/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp4.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (19/2) ≤ t) (h4 : t ≤ (39/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (19/2) ≤ t ∧ t ≤ (39/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (6904441/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7086471/1048576) := imul_nn (6904441/1048576) (7086471/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (13663/2048) (91015/1048576) (by norm_num) hx2
  have hc2 : (4446246283/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (1916893537/2000000000) := cos_encl2 _ (13663/2048) (isub (4446246283/5000000000) (1916893537/2000000000) (imul_nn (9221046591/10000000000) (462795683/500000000) pt22.1 hd2.1 (by norm_num)) (imul_px (-13142161/400000000) (13142161/400000000) pt22.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (2967582701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (28679023/62500000) := sin_encl2 _ (13663/2048) (iadd (2967582701/10000000000) (28679023/62500000) (imul_nn (3770983677/10000000000) (236577669/625000000) pt22.2 hd2.1 (by norm_num)) (imul_px (-50212561/625000000) (50212561/625000000) pt22.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (2223122611/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (1694310923/2500000000) := imul_nn (2223122611/5000000000) (1694310923/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (370947749/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (811165457/2500000000) := imul_nn (370947749/2500000000) (811165457/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (7223122611/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4194310923/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (370947749/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (811165457/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (10943795/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (11231949/1048576) := imul_nn (10943795/1048576) (11231949/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (2707/256) (144077/1048576) (by norm_num) hx3
  have hc3 : (-2087433/3906250) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-559504297/2000000000) := cos_encl2 _ (2707/256) (isub (-2087433/3906250) (-559504297/2000000000) (imul_py (-817996281/2000000000) (-50642107/125000000) pt23.1 hd3.1 (by norm_num)) (imul_nx (-50153883/400000000) (50153883/400000000) pt23.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-9687330047/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-529827313/625000000) := sin_encl2 _ (2707/256) (iadd (-9687330047/10000000000) (-529827313/625000000) (imul_py (-1825071247/2000000000) (-451960541/500000000) pt23.2 hd3.1 (by norm_num)) (imul_nx (-140493453/2500000000) (140493453/2500000000) pt23.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-192828857/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-233126693/2500000000) := imul_px (-192828857/625000000) (-233126693/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (-5592984243/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-282574449/1000000000) := imul_px (-5592984243/10000000000) (-282574449/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (1136098351/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (396118423/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-4109193247/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (209458669/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-396118423/500000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-40064634159/10000000000) (2042222023/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (-578486571/625000000) (-699380079/2500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-11448557551/2000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (128692373/1000000000) := iadd (-11448557551/2000000000) (128692373/1000000000) (iadd (-47987002619/10000000000) (2042222023/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (21585868669/2000000000) (15448618497/1000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-209458669/10000000000) (128412289/625000000) hM hI3 (by norm_num)
  have f3 := icmul (-16778952729/10000000000) (-847723347/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (114351980191/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (10717162273/625000000) := isub (114351980191/10000000000) (10717162273/625000000) (isub (105874746721/10000000000) (154695643639/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (192828857/1250000000) hM hr3 (by norm_num)
  have u2 := imul_px (-5453159637/1000000000) (-5368914531/2000000000) hT hi3 (by norm_num)
  have hY := iadd (-5453159637/1000000000) (-25301941799/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7520325423/2500000000) (-4429407167/5000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (0) (1398246061/5000000000) hM hi3 (by norm_num)
  have hYI := isub (-16438896907/5000000000) (-4429407167/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1529/16) (-361/4) hm hsq (by norm_num)
  have hwi := imul_nn (0) (39/4) hT h2s (by norm_num)
  have g1 := imul_nx (84158736173/10000000000) (294835322353/10000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-5453159637/1000000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (29627139803/10000000000) (294835322353/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7520325423/2500000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_nx (127511720111/5000000000) (267239778361/5000000000) hw hi3 (by norm_num)
  have hZI := isub (-282280429207/5000000000) (-127511720111/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-43768840751/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (36742591981/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10309914129/1000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (7233180353/400000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (10309914129/1000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (39/4) (9686333/16777216) (0) (10309914129/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (39/4) ≤ t) (h4 : t ≤ (10)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (39/4) ≤ t ∧ t ≤ (10) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (7086257/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (7268175/1048576) := imul_nn (7086257/1048576) (7268175/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (7009/1024) (90959/1048576) (by norm_num) hx2
  have hc2 : (1594119403/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (8926265179/10000000000) := cos_encl2 _ (7009/1024) (isub (1594119403/2000000000) (8926265179/10000000000) (imul_nn (8432508079/10000000000) (1692870823/2000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-57738883/1250000000) (57738883/1250000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (4570637113/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6059156647/10000000000) := sin_encl2 _ (7009/1024) (iadd (4570637113/10000000000) (6059156647/10000000000) (imul_nn (530487973/1000000000) (532491403/1000000000) pt24.2 hd2.1 (by norm_num)) (imul_px (-734242617/10000000000) (734242617/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (3985297557/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (6311824127/10000000000) := imul_nn (3985297557/10000000000) (6311824127/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (2285318011/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1071117941/2500000000) := imul_nn (2285318011/10000000000) (1071117941/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (13985297557/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (16311824127/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2285318011/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1071117941/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3 : (11231447/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (11519785/1048576) := imul_nn (11231447/1048576) (11519785/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (11109/1024) (144169/1048576) (by norm_num) hx3
  have hc3 : (-2824229017/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-90203453/10000000000) := cos_encl2 _ (11109/1024) (isub (-2824229017/10000000000) (-90203453/10000000000) (imul_py (-183017741/1250000000) (-725145271/5000000000) pt25.1 hd3.1 (by norm_num)) (imul_nx (-1360087089/10000000000) (1360087089/10000000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-5046773783/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9597425019/10000000000) := sin_encl2 _ (11109/1024) (iadd (-5046773783/5000000000) (-9597425019/10000000000) (imul_py (-9892242293/10000000000) (-2449682573/2500000000) pt25.2 hd3.1 (by norm_num)) (imul_nx (-201305273/10000000000) (201305273/10000000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-1630569859/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-6013561/2000000000) := imul_px (-1630569859/10000000000) (-6013561/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1165502821/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (-1599570169/5000000000) := imul_px (-1165502821/2000000000) (-1599570169/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (6177363849/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (8140878161/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-1771098047/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (542665713/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-8140878161/10000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-1771098047/500000000) (542665713/500000000) hT hI3 (by norm_num)
  have e3 := icmul (-4891709577/10000000000) (-18040683/2000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-24227274339/5000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (2152622169/2000000000) := iadd (-24227274339/5000000000) (2152622169/2000000000) (iadd (-43562839101/10000000000) (542665713/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24091719011/2000000000) (8140878161/500000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-542665713/10000000000) (1771098047/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (-3496508463/2000000000) (-4798710507/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (64142459011/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (11302673203/625000000) := isub (64142459011/5000000000) (11302673203/625000000) (isub (7417968563/625000000) (163360228933/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (81528493/1000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-1165502821/200000000) (-6238323659/2000000000) hT hi3 (by norm_num)
  have hY := iadd (-1165502821/200000000) (-6075266673/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1630569859/1000000000) (-146580549/5000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (0) (2913757053/10000000000) hM hi3 (by norm_num)
  have hYI := isub (-19219455643/10000000000) (-146580549/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-201/2) (-1521/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (10) hT h2s (by norm_num)
  have g1 := imul_nx (357290089/1250000000) (16387227083/1000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-1165502821/200000000) (0) hwi hi3 (by norm_num)
  have hZ := iadd (-27708410169/5000000000) (16387227083/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1630569859/1000000000) (0) hwi hr3 (by norm_num)
  have g4 := imul_nx (304118278381/10000000000) (585665167553/10000000000) hw hi3 (by norm_num)
  have hZI := isub (-601970866143/10000000000) (-304118278381/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-34805738117/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (22226344447/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55855042811/5000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (36400953823/2000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (55855042811/5000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (10) (9686333/16777216) (0) (55855042811/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

end RB2_G3_c3
end EM


set_option maxHeartbeats 8000000 in
theorem band_glue_ten
    (H0 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → (2:ℝ) ≤ t → t ≤ ((149:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H1 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ ((149:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H2 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((149:ℝ)/64) ≤ t → t ≤ ((85:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H3 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((149:ℝ)/64) ≤ t → t ≤ ((85:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H4 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((85:ℝ)/32) ≤ t → t ≤ ((191:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H5 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((85:ℝ)/32) ≤ t → t ≤ ((191:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H6 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((191:ℝ)/64) ≤ t → t ≤ ((53:ℝ)/16) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H7 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((191:ℝ)/64) ≤ t → t ≤ ((53:ℝ)/16) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H8 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((53:ℝ)/16) ≤ t → t ≤ ((445:ℝ)/128) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H9 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((53:ℝ)/16) ≤ t → t ≤ ((233:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H10 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((445:ℝ)/128) ≤ t → t ≤ ((233:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H11 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((233:ℝ)/64) ≤ t → t ≤ ((487:ℝ)/128) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H12 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((233:ℝ)/64) ≤ t → t ≤ ((127:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H13 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((487:ℝ)/128) ≤ t → t ≤ ((127:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H14 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((127:ℝ)/32) ≤ t → t ≤ ((275:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H15 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((127:ℝ)/32) ≤ t → t ≤ ((275:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H16 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((275:ℝ)/64) ≤ t → t ≤ ((37:ℝ)/8) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H17 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((275:ℝ)/64) ≤ t → t ≤ ((37:ℝ)/8) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H18 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((37:ℝ)/8) ≤ t → t ≤ ((613:ℝ)/128) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H19 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((37:ℝ)/8) ≤ t → t ≤ ((317:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H20 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((613:ℝ)/128) ≤ t → t ≤ ((317:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H21 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((317:ℝ)/64) ≤ t → t ≤ ((655:ℝ)/128) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H22 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((317:ℝ)/64) ≤ t → t ≤ ((169:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H23 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((655:ℝ)/128) ≤ t → t ≤ ((169:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H24 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((169:ℝ)/32) ≤ t → t ≤ ((697:ℝ)/128) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H25 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((169:ℝ)/32) ≤ t → t ≤ ((359:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H26 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((697:ℝ)/128) ≤ t → t ≤ ((359:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H27 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((359:ℝ)/64) ≤ t → t ≤ ((95:ℝ)/16) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H28 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((359:ℝ)/64) ≤ t → t ≤ ((95:ℝ)/16) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H29 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((95:ℝ)/16) ≤ t → t ≤ ((401:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H30 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((95:ℝ)/16) ≤ t → t ≤ ((401:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H31 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ ((3:ℝ)/4) → ((401:ℝ)/64) ≤ t → t ≤ ((211:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H32 : ∀ σ t : ℝ, ((3:ℝ)/4) ≤ σ → σ ≤ (1:ℝ) → ((401:ℝ)/64) ≤ t → t ≤ ((211:ℝ)/32) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H33 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((211:ℝ)/32) ≤ t → t ≤ ((443:ℝ)/64) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H34 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((443:ℝ)/64) ≤ t → t ≤ ((29:ℝ)/4) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H35 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((29:ℝ)/4) ≤ t → t ≤ ((15:ℝ)/2) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H36 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((15:ℝ)/2) ≤ t → t ≤ ((31:ℝ)/4) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H37 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((31:ℝ)/4) ≤ t → t ≤ (8:ℝ) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H38 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (8:ℝ) ≤ t → t ≤ ((33:ℝ)/4) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H39 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((33:ℝ)/4) ≤ t → t ≤ ((17:ℝ)/2) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H40 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((17:ℝ)/2) ≤ t → t ≤ (9:ℝ) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H41 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (9:ℝ) ≤ t → t ≤ ((19:ℝ)/2) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H42 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((19:ℝ)/2) ≤ t → t ≤ ((39:ℝ)/4) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0)
    (H43 : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → ((39:ℝ)/4) ≤ t → t ≤ (10:ℝ) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0) :
    ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) → riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  intro σ t hA hB hT0 hT1
  rcases le_total t ((149:ℝ)/64) with ht0 | ht0
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H0 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H1 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((85:ℝ)/32) with ht1 | ht1
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H2 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H3 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((191:ℝ)/64) with ht2 | ht2
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H4 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H5 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((53:ℝ)/16) with ht3 | ht3
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H6 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H7 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((445:ℝ)/128) with ht4 | ht4
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H8 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H9 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((233:ℝ)/64) with ht5 | ht5
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H10 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H9 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((487:ℝ)/128) with ht6 | ht6
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H11 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H12 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((127:ℝ)/32) with ht7 | ht7
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H13 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H12 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((275:ℝ)/64) with ht8 | ht8
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H14 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H15 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((37:ℝ)/8) with ht9 | ht9
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H16 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H17 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((613:ℝ)/128) with ht10 | ht10
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H18 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H19 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((317:ℝ)/64) with ht11 | ht11
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H20 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H19 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((655:ℝ)/128) with ht12 | ht12
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H21 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H22 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((169:ℝ)/32) with ht13 | ht13
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H23 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H22 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((697:ℝ)/128) with ht14 | ht14
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H24 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H25 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((359:ℝ)/64) with ht15 | ht15
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H26 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H25 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((95:ℝ)/16) with ht16 | ht16
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H27 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H28 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((401:ℝ)/64) with ht17 | ht17
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H29 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H30 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((211:ℝ)/32) with ht18 | ht18
  · rcases le_total σ ((3:ℝ)/4) with hs0 | hs0
    · exact H31 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    exact H32 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((443:ℝ)/64) with ht19 | ht19
  · exact H33 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((29:ℝ)/4) with ht20 | ht20
  · exact H34 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((15:ℝ)/2) with ht21 | ht21
  · exact H35 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((31:ℝ)/4) with ht22 | ht22
  · exact H36 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t (8:ℝ) with ht23 | ht23
  · exact H37 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((33:ℝ)/4) with ht24 | ht24
  · exact H38 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((17:ℝ)/2) with ht25 | ht25
  · exact H39 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t (9:ℝ) with ht26 | ht26
  · exact H40 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((19:ℝ)/2) with ht27 | ht27
  · exact H41 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total t ((39:ℝ)/4) with ht28 | ht28
  · exact H42 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  exact H43 σ t (by linarith) (by linarith) (by linarith) (by linarith)


-- @@PRELUDE_END
-- UNCONDITIONAL (10-28): every hypothesis of band_glue_ten discharged by its kernel-CLEAN tile.
theorem zeta_ne_zero_band_two_ten : ∀ σ t : ℝ, ((1:ℝ)/2) ≤ σ → σ ≤ (1:ℝ) → (2:ℝ) ≤ t → t ≤ (10:ℝ) →
    riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 :=
  band_glue_ten (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c0.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c0.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c0.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c0.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c1.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c1.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c1.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c1.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c2.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c2.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c2.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c2.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c3.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c3.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c3.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c3.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c4.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c4.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c4.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c5.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c4.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c5.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c5.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c5.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c6.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c6.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c6.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c6.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c7.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c7.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c7.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c7.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c8.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c8.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3s_c8.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile0 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile1 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile2 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile3 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile4 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile5 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile6 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile7 σ t h1 h2 h3 h4) (fun σ t h1 h2 h3 h4 => EM.RB2_G3_c3.tile8 σ t h1 h2 h3 h4)

#print axioms zeta_ne_zero_band_two_ten
