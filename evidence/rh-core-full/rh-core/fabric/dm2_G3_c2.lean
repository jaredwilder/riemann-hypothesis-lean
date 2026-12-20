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

-- @@PRELUDE_END

namespace EM
namespace RB2_G3_c2

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4171337857/5000000000) ≤ Real.cos (3815/1024) ∧ Real.cos (3815/1024) ≤ (-8342675713/10000000000)) ∧ ((-5513597913/10000000000) ≤ Real.sin (3815/1024) ∧ Real.sin (3815/1024) ≤ (-689199739/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-3633353483/5000000000) ≤ Real.cos (7985/2048) ∧ Real.cos (7985/2048) ≤ (-1453341393/2000000000)) ∧ ((-274794381/400000000) ≤ Real.sin (7985/2048) ∧ Real.sin (7985/2048) ≤ (-1717464881/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 3 4 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 2 4 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9946488811/10000000000) ≤ Real.cos (791/128) ∧ Real.cos (791/128) ≤ (2486622203/2500000000)) ∧ ((-258282829/2500000000) ≤ Real.sin (791/128) ∧ Real.sin (791/128) ≤ (-206626263/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 3 4 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 2 4 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-5972943797/10000000000) ≤ Real.cos (2085/512) ∧ Real.cos (2085/512) ≤ (-1493235949/2500000000)) ∧ ((-4010110423/5000000000) ≤ Real.sin (2085/512) ∧ Real.sin (2085/512) ≤ (-1604044169/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt10 : ((246336543/250000000) ≤ Real.cos (13219/2048) ∧ Real.cos (13219/2048) ≤ (9853461721/10000000000)) ∧ ((341132943/2000000000) ≤ Real.sin (13219/2048) ∧ Real.sin (13219/2048) ≤ (426416179/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt11 : ((-2250081143/5000000000) ≤ Real.cos (8695/2048) ∧ Real.cos (8695/2048) ≤ (-900032457/2000000000)) ∧ ((-2232550943/2500000000) ≤ Real.sin (8695/2048) ∧ Real.sin (8695/2048) ≤ (-8930203771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt12 : ((1804515981/2000000000) ≤ Real.cos (13781/2048) ∧ Real.cos (13781/2048) ≤ (4511289953/5000000000)) ∧ ((2155983061/5000000000) ≤ Real.sin (13781/2048) ∧ Real.sin (13781/2048) ≤ (4311966123/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((-90390749/312500000) ≤ Real.cos (4525/1024) ∧ Real.cos (4525/1024) ≤ (-2892503967/10000000000)) ∧ ((-1196566839/1250000000) ≤ Real.sin (4525/1024) ∧ Real.sin (4525/1024) ≤ (-9572534711/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((7516522953/10000000000) ≤ Real.cos (14343/2048) ∧ Real.cos (14343/2048) ≤ (3758261477/5000000000)) ∧ ((824449463/1250000000) ≤ Real.sin (14343/2048) ∧ Real.sin (14343/2048) ≤ (1319119141/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((-599076421/5000000000) ≤ Real.cos (9405/2048) ∧ Real.cos (9405/2048) ≤ (-1198152841/10000000000)) ∧ ((-1985592403/2000000000) ≤ Real.sin (9405/2048) ∧ Real.sin (9405/2048) ≤ (-4963981007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 2 2 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 1 2 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((1360974119/2500000000) ≤ Real.cos (7453/1024) ∧ Real.cos (7453/1024) ≤ (5443896477/10000000000)) ∧ ((8388324693/10000000000) ≤ Real.sin (7453/1024) ∧ Real.sin (7453/1024) ≤ (4194162347/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 2 2 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 1 2 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((532108773/10000000000) ≤ Real.cos (305/64) ∧ Real.cos (305/64) ≤ (266054387/5000000000)) ∧ ((-4992916489/5000000000) ≤ Real.sin (305/64) ∧ Real.sin (305/64) ≤ (-9985832977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt22 : ((741778821/2500000000) ≤ Real.cos (3867/512) ∧ Real.cos (3867/512) ≤ (593423057/2000000000)) ∧ ((9549671559/10000000000) ≤ Real.sin (3867/512) ∧ Real.sin (3867/512) ≤ (238741789/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt23 : ((1120831993/5000000000) ≤ Real.cos (5057/1024) ∧ Real.cos (5057/1024) ≤ (2241663987/10000000000)) ∧ ((-4872754421/5000000000) ≤ Real.sin (5057/1024) ∧ Real.sin (5057/1024) ≤ (-9745508841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt24 : ((131709339/5000000000) ≤ Real.cos (16031/2048) ∧ Real.cos (16031/2048) ≤ (263418679/10000000000)) ∧ ((9996529927/10000000000) ≤ Real.sin (16031/2048) ∧ Real.sin (16031/2048) ≤ (1249566241/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (21/4) ≤ t) (h4 : t ≤ (11/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (21/4) ≤ t ∧ t ≤ (11/2) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (3815623/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3997497/1048576) := imul_nn (3815623/1048576) (3997497/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (3815/1024) (90937/1048576) (by norm_num) hx2
  have hc2 : (-8820838531/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3916569921/5000000000) := cos_encl2 _ (3815/1024) (isub (-8820838531/10000000000) (-3916569921/5000000000) (imul_py (-4171337857/5000000000) (-8311302659/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-478162817/10000000000) (478162817/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-6237110469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-596168899/1250000000) := sin_encl2 _ (3815/1024) (iadd (-6237110469/10000000000) (-596168899/1250000000) (imul_py (-5513597913/10000000000) (-1373215937/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-180878139/2500000000) (180878139/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-5244903381/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3916568987/10000000000) := imul_px (-5244903381/10000000000) (-3916568987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3708609071/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2384675027/10000000000) := imul_px (-3708609071/10000000000) (-2384675027/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4755096619/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6083431013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3708609071/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2384675027/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-760428877/5000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-20397349891/10000000000) (-12519543891/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-5244903381/5000000000) (-3916568987/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-32408014407/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-4070536373/2000000000) := iadd (-32408014407/10000000000) (-4070536373/2000000000) (iadd (-4383641529/2000000000) (-12519543891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (24964257249/10000000000) (8364717643/2500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (231788067/2500000000) hM hI2 (by norm_num)
  have f3 := icmul (-3708609071/5000000000) (-2384675027/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (5761291007/2000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (20438044357/5000000000) := isub (5761291007/2000000000) (20438044357/5000000000) (isub (24037104981/10000000000) (8364717643/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (655612923/5000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-20397349891/10000000000) (-12519543891/10000000000) hT hi2 (by norm_num)
  have hY := iadd (-20397349891/10000000000) (-2241663609/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7211742149/2500000000) (-20561987181/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (231788067/2500000000) hM hi2 (by norm_num)
  have hYI := isub (-930441277/312500000) (-20561987181/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-61/2) (-441/16) hm hsq (by norm_num)
  have hwi := imul_nn (21/8) (11/2) hT h2s (by norm_num)
  have g1 := imul_nx (1686725511/156250000) (159969553121/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-20397349891/10000000000) (-1251954389/2000000000) hwi hi2 (by norm_num)
  have hZ := iadd (87553082813/10000000000) (19213722647/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7211742149/2500000000) (-1028099359/1000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (65727605431/10000000000) (56556288333/5000000000) hw hi2 (by norm_num)
  have hZI := isub (-70979772631/5000000000) (-76008599021/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-5788952567/2500000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-3749432703/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8293116893/2500000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (52596124187/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3749432703/10000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (3749432703/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (8293116893/2500000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (11/2) (9975795/16777216) (3749432703/10000000000) (8293116893/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (11/2) ≤ t) (h4 : t ≤ (23/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/2) ≤ t ∧ t ≤ (23/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (3997439/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4179201/1048576) := imul_nn (3997439/1048576) (4179201/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (7985/2048) (90881/1048576) (by norm_num) hx2
  have hc2 : (-3931061853/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1660999263/2500000000) := cos_encl2 _ (7985/2048) (isub (-3931061853/5000000000) (-1660999263/2500000000) (imul_py (-3633353483/5000000000) (-226231681/312500000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-29770837/500000000) (29770837/500000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-7499671381/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3107122511/5000000000) := sin_encl2 _ (7985/2048) (iadd (-7499671381/10000000000) (-3107122511/5000000000) (imul_py (-274794381/400000000) (-3422028439/5000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-39363241/625000000) (39363241/625000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2779681149/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-987635841/2500000000) := imul_px (-2779681149/5000000000) (-987635841/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-5303069741/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1847505669/5000000000) := imul_px (-5303069741/10000000000) (-1847505669/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2220318851/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1512364159/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5303069741/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1847505669/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3 : (6335867/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6623877/1048576) := imul_nn (6335867/1048576) (6623877/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (791/128) (144005/1048576) (by norm_num) hx3
  have hc3 : (2427701639/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5044186367/5000000000) := cos_encl2 _ (791/128) (isub (2427701639/2500000000) (5044186367/5000000000) (imul_nn (4926345239/5000000000) (2486622203/2500000000) pt6.1 hd3.1 (by norm_num)) (imul_nx (-70941961/5000000000) (70941961/5000000000) pt6.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (-2399121117/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (342601221/10000000000) := sin_encl2 _ (791/128) (iadd (-2399121117/10000000000) (342601221/10000000000) (imul_py (-258282829/2500000000) (-51169429/500000000) pt6.2 hd3.1 (by norm_num)) (imul_px (-1365989801/10000000000) (1365989801/10000000000) pt6.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (4260045369/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2912263207/5000000000) := imul_nn (4260045369/10000000000) (2912263207/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (-1385133627/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (39560193/2000000000) := imul_px (-1385133627/10000000000) (39560193/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (8700683071/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (237479661/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-836025421/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-3497210373/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-237479661/400000000) (-2175170767/10000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-19228584683/5000000000) (-19234657051/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (12780136107/10000000000) (8736789621/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-1975876549/625000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-15375971/39062500) := iadd (-1975876549/625000000) (-15375971/39062500) (iadd (-44394160891/10000000000) (-10704913909/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4785375689/1000000000) (34137701269/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (874302593/10000000000) (836025421/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (-4155400881/10000000000) (118680579/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (43916252311/10000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (35778250413/5000000000) := isub (43916252311/10000000000) (35778250413/5000000000) (isub (22254827603/5000000000) (13480219989/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2912263207/10000000000) (-532505671/5000000000) hM hr3 (by norm_num)
  have u2 := imul_px (-1991129589/2500000000) (1137355549/10000000000) hT hi3 (by norm_num)
  have hY := iadd (-10876781563/10000000000) (72344207/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23430249529/10000000000) (33491026881/10000000000) hT hr3 (by norm_num)
  have v2 := imul_nx (-98900483/10000000000) (346283407/5000000000) hM hi3 (by norm_num)
  have hYI := isub (4547536543/2000000000) (8397481841/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-535/16) (-243/8) hm hsq (by norm_num)
  have hwi := imul_nn (0) (23/8) hT h2s (by norm_num)
  have g1 := imul_py (-194757601969/10000000000) (-129398878083/10000000000) hw hr3 (by norm_num)
  have g2 := imul_px (-1991129589/5000000000) (22747111/400000000) hwi hi3 (by norm_num)
  have hZ := iadd (-198739861147/10000000000) (-32207550077/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (16745513441/10000000000) hwi hr3 (by norm_num)
  have g4 := imul_nx (-826746221/1250000000) (46315405653/10000000000) hw hi3 (by norm_num)
  have hZI := isub (-46315405653/10000000000) (23359483209/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-37170748587/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-2076474469/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25834749583/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (60836534003/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2076474469/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (2076474469/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (25834749583/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (23/4) (9686333/16777216) (2076474469/10000000000) (25834749583/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (11/2) ≤ t) (h4 : t ≤ (23/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (11/2) ≤ t ∧ t ≤ (23/4) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (3997439/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4179201/1048576) := imul_nn (3997439/1048576) (4179201/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (7985/2048) (90881/1048576) (by norm_num) hx2
  have hc2 : (-3931061853/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1660999263/2500000000) := cos_encl2 _ (7985/2048) (isub (-3931061853/5000000000) (-1660999263/2500000000) (imul_py (-3633353483/5000000000) (-226231681/312500000) pt3.1 hd2.1 (by norm_num)) (imul_nx (-29770837/500000000) (29770837/500000000) pt3.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-7499671381/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3107122511/5000000000) := sin_encl2 _ (7985/2048) (iadd (-7499671381/10000000000) (-3107122511/5000000000) (imul_py (-274794381/400000000) (-3422028439/5000000000) pt3.2 hd2.1 (by norm_num)) (imul_nx (-39363241/625000000) (39363241/625000000) pt3.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-2337423991/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3321997733/10000000000) := imul_px (-2337423991/5000000000) (-3321997733/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-2229666241/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-310712177/1000000000) := imul_px (-2229666241/5000000000) (-310712177/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2662576009/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6678002267/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2229666241/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-310712177/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-1669500567/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-6410290443/2500000000) (-3417833947/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (-2337423991/2500000000) (-3321997733/5000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-36660358303/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-23733165201/10000000000) := iadd (-36660358303/10000000000) (-23733165201/10000000000) (iadd (-27310662339/10000000000) (-3417833947/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (29288336099/10000000000) (9599628259/2500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (1114833121/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-2229666241/2500000000) (-310712177/500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (17193873259/5000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (23658589/5000000) := isub (17193873259/5000000000) (23658589/5000000) (isub (14086751489/5000000000) (9599628259/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (292177999/2500000000) hM hr2 (by norm_num)
  have u2 := imul_px (-6410290443/2500000000) (-3417833947/2000000000) hT hi2 (by norm_num)
  have hY := iadd (-6410290443/2500000000) (-15920457739/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26880375897/10000000000) (-18270987531/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (1114833121/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-13997604509/5000000000) (-18270987531/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-533/16) (-121/4) hm hsq (by norm_num)
  have hwi := imul_nn (11/4) (23/4) hT h2s (by norm_num)
  have g1 := imul_nx (100490431423/10000000000) (155730873401/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-6410290443/2500000000) (-8544584867/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (74849269651/10000000000) (73593144267/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-26880375897/10000000000) (-1827098753/2000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (46995216771/5000000000) (148551513307/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-43857972301/2500000000) (-103125927307/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-12790704933/5000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-1194955573/2500000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4526697279/1250000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (7127233609/1250000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1194955573/2500000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (1194955573/2500000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (4526697279/1250000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (23/4) (9975795/16777216) (1194955573/2500000000) (4526697279/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (23/4) ≤ t) (h4 : t ≤ (6)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/4) ≤ t ∧ t ≤ (6) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (16325/4096) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (17035/4096) := imul_nn (16325/4096) (17035/4096) hT hL2 (by norm_num)
  have hd2 := dtrig _ (2085/512) (355/4096) (by norm_num) hx2
  have hc2 : (-208376741/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5255398473/10000000000) := cos_encl2 _ (2085/512) (isub (-208376741/312500000) (-5255398473/10000000000) (imul_py (-5972943797/10000000000) (-1487627597/2500000000) pt9.1 hd2.1 (by norm_num)) (imul_nx (-139022383/2000000000) (139022383/2000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-8537895419/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-934052953/1250000000) := sin_encl2 _ (2085/512) (iadd (-8537895419/10000000000) (-934052953/1250000000) (imul_py (-4010110423/5000000000) (-7990098197/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_nx (-517674573/10000000000) (517674573/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-4715028523/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3124877901/10000000000) := imul_px (-4715028523/10000000000) (-3124877901/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1509301293/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4443128637/10000000000) := imul_px (-1509301293/2500000000) (-4443128637/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (5284971477/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6875122099/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1509301293/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4443128637/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3 : (1655969/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1728095/262144) := imul_nn (1655969/262144) (1728095/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (13219/2048) (36063/262144) (by norm_num) hx3
  have hc3 : (2381393577/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (126101363/125000000) := cos_encl2 _ (13219/2048) (isub (2381393577/2500000000) (126101363/125000000) (imul_nn (9760221627/10000000000) (9853461721/10000000000) pt10.1 hd3.1 (by norm_num)) (imul_px (-234647319/10000000000) (234647319/10000000000) pt10.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (166994739/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (765299951/2500000000) := sin_encl2 _ (13219/2048) (iadd (166994739/5000000000) (765299951/2500000000) (imul_nn (844762283/5000000000) (426416179/2500000000) pt10.2 hd3.1 (by norm_num)) (imul_px (-84720943/625000000) (84720943/625000000) pt10.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1044696403/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (582437417/1000000000) := imul_nn (1044696403/2500000000) (582437417/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (36629561/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1767385047/10000000000) := imul_nn (36629561/2500000000) (1767385047/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (9463757089/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (12699496269/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-368167933/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-267574359/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1269949627/2000000000) (-295742409/1250000000) hM hS3 (by norm_num)
  have e2 := imul_px (-1104503799/312500000) (-7692762821/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (3134089209/2500000000) (1747312251/1000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-29157512867/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (-69585601/2500000000) := iadd (-29157512867/10000000000) (-69585601/2500000000) (iadd (-41693869703/10000000000) (-8875732457/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (54416603261/10000000000) (38098488807/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (668935897/10000000000) (368167933/1250000000) hM hI3 (by norm_num)
  have f3 := icmul (109888683/2500000000) (5302155141/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (2885569041/625000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (15017697397/2000000000) := isub (2885569041/625000000) (15017697397/2000000000) (isub (51471259797/10000000000) (75528041717/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-582437417/2000000000) (-1044696403/10000000000) hM hr3 (by norm_num)
  have u2 := imul_nn (842479903/10000000000) (5302155141/5000000000) hT hi3 (by norm_num)
  have hY := iadd (-1034853591/5000000000) (9559613879/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24028017269/10000000000) (1747312251/500000000) hT hr3 (by norm_num)
  have v2 := imul_py (-220923131/2500000000) (-36629561/10000000000) hM hi3 (by norm_num)
  have hYI := isub (2406464683/1000000000) (4478742193/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-291/8) (-531/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3) hT h2s (by norm_num)
  have g1 := imul_py (-105930805217/5000000000) (-69341723749/5000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (5302155141/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-105930805217/5000000000) (-133381292357/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1747312251/1000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-12857726217/2000000000) (-2431287111/5000000000) hw hi3 (by norm_num)
  have hZI := isub (2431287111/5000000000) (16352350719/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-19911182271/5000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-2948524711/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2838920739/1000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (65327323393/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2948524711/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (2948524711/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2838920739/1000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (6) (9686333/16777216) (2948524711/10000000000) (2838920739/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (23/4) ≤ t) (h4 : t ≤ (6)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (23/4) ≤ t ∧ t ≤ (6) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (16325/4096) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (17035/4096) := imul_nn (16325/4096) (17035/4096) hT hL2 (by norm_num)
  have hd2 := dtrig _ (2085/512) (355/4096) (by norm_num) hx2
  have hc2 : (-208376741/312500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-5255398473/10000000000) := cos_encl2 _ (2085/512) (isub (-208376741/312500000) (-5255398473/10000000000) (imul_py (-5972943797/10000000000) (-1487627597/2500000000) pt9.1 hd2.1 (by norm_num)) (imul_nx (-139022383/2000000000) (139022383/2000000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-8537895419/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-934052953/1250000000) := sin_encl2 _ (2085/512) (iadd (-8537895419/10000000000) (-934052953/1250000000) (imul_py (-4010110423/5000000000) (-7990098197/10000000000) pt9.2 hd2.1 (by norm_num)) (imul_nx (-517674573/10000000000) (517674573/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-1982425357/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-262769861/1000000000) := imul_px (-1982425357/5000000000) (-262769861/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1015332871/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-3736210921/10000000000) := imul_px (-1015332871/2000000000) (-3736210921/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3017574643/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (737230139/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1015332871/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-3736210921/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-460768837/2500000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-3045998613/1000000000) (-4296642559/2000000000) hT hI2 (by norm_num)
  have e3 := icmul (-1982425357/2500000000) (-262769861/500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-20116381453/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-5347722003/2000000000) := iadd (-20116381453/5000000000) (-5347722003/2000000000) (iadd (-16151530739/5000000000) (-4296642559/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17351054197/5000000000) (2211690417/500000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (1269166089/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-1015332871/1000000000) (-3736210921/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (40905364147/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (1087742741/200000000) := isub (40905364147/10000000000) (1087742741/200000000) (isub (6686588461/2000000000) (2211690417/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (991212679/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-3045998613/1000000000) (-4296642559/2000000000) hT hi2 (by norm_num)
  have hY := iadd (-3045998613/1000000000) (-5123000029/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5947276071/2500000000) (-15109267007/10000000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (1269166089/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-25058270373/10000000000) (-15109267007/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-145/4) (-529/16) hm hsq (by norm_num)
  have hwi := imul_nn (23/8) (6) hT h2s (by norm_num)
  have g1 := imul_nx (86878285293/10000000000) (143725838383/10000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-3045998613/1000000000) (-10741606397/10000000000) hwi hi2 (by norm_num)
  have hZ := iadd (56418299163/10000000000) (66492115993/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-5947276071/2500000000) (-7554633503/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (4941138943/400000000) (184029082869/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-207818187153/10000000000) (-65541553539/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-27636000383/10000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-5967607283/10000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19900453259/5000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (61454476109/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5967607283/10000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (5967607283/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (19900453259/5000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (6) (9975795/16777216) (5967607283/10000000000) (19900453259/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6) ≤ t) (h4 : t ≤ (25/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6) ≤ t ∧ t ≤ (25/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (545113/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (567847/131072) := imul_nn (545113/131072) (567847/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (8695/2048) (11367/131072) (by norm_num) hx2
  have hc2 : (-2637309637/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3708782581/10000000000) := cos_encl2 _ (8695/2048) (isub (-2637309637/5000000000) (-3708782581/10000000000) (imul_py (-2250081143/5000000000) (-4483239569/10000000000) pt11.1 hd2.1 (by norm_num)) (imul_nx (-193614247/2500000000) (193614247/2500000000) pt11.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-9320472821/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4253176489/5000000000) := sin_encl2 _ (8695/2048) (iadd (-9320472821/10000000000) (-4253176489/5000000000) (imul_py (-2232550943/2500000000) (-8896622027/10000000000) pt11.2 hd2.1 (by norm_num)) (imul_nx (-390269049/10000000000) (390269049/10000000000) pt11.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3729719937/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-551313701/2500000000) := imul_px (-3729719937/10000000000) (-551313701/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-659057109/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2528953283/5000000000) := imul_px (-659057109/1000000000) (-2528953283/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (6270280063/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1948686299/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-659057109/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2528953283/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3 : (3455935/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3599937/524288) := imul_nn (3455935/524288) (3599937/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (13781/2048) (72001/524288) (by norm_num) hx3
  have hc3 : (1043166399/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1922949313/2000000000) := cos_encl2 _ (13781/2048) (isub (1043166399/1250000000) (1922949313/2000000000) (imul_nn (8937497851/10000000000) (4511289953/5000000000) pt12.1 hd3.1 (by norm_num)) (imul_px (-592166659/10000000000) (592166659/10000000000) pt12.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (3032224697/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (44408369/80000000) := sin_encl2 _ (13781/2048) (iadd (3032224697/10000000000) (44408369/80000000) (imul_nn (4271304699/10000000000) (4311966123/10000000000) pt12.2 hd3.1 (by norm_num)) (imul_px (-619540001/5000000000) (619540001/5000000000) pt12.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (732204669/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2775539069/5000000000) := imul_nn (732204669/2000000000) (2775539069/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1330210287/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (320489891/1000000000) := imul_nn (1330210287/10000000000) (320489891/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (620706463/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6672911667/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-5260360803/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-231625957/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-6672911667/10000000000) (-620706463/2500000000) hM hS3 (by norm_num)
  have e2 := imul_px (-32877255019/10000000000) (-694877871/625000000) hT hI3 (by norm_num)
  have e3 := icmul (2196614007/2000000000) (8326617207/5000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-28567096651/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (1526181313/5000000000) := iadd (-28567096651/10000000000) (1526181313/5000000000) (iadd (-19775083343/5000000000) (-3400217947/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1862119389/312500000) (41705697919/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (231625957/5000000000) (1315090201/5000000000) hM hI3 (by norm_num)
  have f3 := icmul (3990630861/10000000000) (961469673/1000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (11835735829/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (78957513063/10000000000) := isub (11835735829/2500000000) (78957513063/10000000000) (isub (28478820023/5000000000) (20737035981/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2775539069/10000000000) (-228813959/2500000000) hM hr3 (by norm_num)
  have u2 := imul_nn (3990630861/5000000000) (5007654547/2500000000) hT hi3 (by norm_num)
  have hY := iadd (5205722653/10000000000) (1194710147/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2196614007/1000000000) (34694238363/10000000000) hT hr3 (by norm_num)
  have v2 := imul_py (-320489891/2000000000) (-332552571/10000000000) hM hi3 (by norm_num)
  have hYI := isub (22298692641/10000000000) (18148343909/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-631/16) (-289/8) hm hsq (by norm_num)
  have hwi := imul_nn (0) (25/8) hT h2s (by norm_num)
  have g1 := imul_py (-54730161017/2500000000) (-66127234169/5000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (5007654547/5000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-54730161017/2500000000) (-30559789811/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (8673559591/5000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-31598300191/2500000000) (-48053846617/10000000000) hw hi3 (by norm_num)
  have hZI := isub (48053846617/10000000000) (71870159973/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-44205906829/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-2946030901/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (30529428479/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (71800953409/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2946030901/10000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (2946030901/10000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (30529428479/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (25/4) (9686333/16777216) (2946030901/10000000000) (30529428479/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (6) ≤ t) (h4 : t ≤ (25/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6) ≤ t ∧ t ≤ (25/4) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (545113/131072) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (567847/131072) := imul_nn (545113/131072) (567847/131072) hT hL2 (by norm_num)
  have hd2 := dtrig _ (8695/2048) (11367/131072) (by norm_num) hx2
  have hc2 : (-2637309637/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3708782581/10000000000) := cos_encl2 _ (8695/2048) (isub (-2637309637/5000000000) (-3708782581/10000000000) (imul_py (-2250081143/5000000000) (-4483239569/10000000000) pt11.1 hd2.1 (by norm_num)) (imul_nx (-193614247/2500000000) (193614247/2500000000) pt11.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-9320472821/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4253176489/5000000000) := sin_encl2 _ (8695/2048) (iadd (-9320472821/10000000000) (-4253176489/5000000000) (imul_py (-2232550943/2500000000) (-8896622027/10000000000) pt11.2 hd2.1 (by norm_num)) (imul_nx (-390269049/10000000000) (390269049/10000000000) pt11.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-784077057/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-28974857/156250000) := imul_px (-784077057/2500000000) (-28974857/156250000) hp2 hc2 (by norm_num)
  have hi2 : (-5541987787/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2126587737/5000000000) := imul_px (-5541987787/10000000000) (-2126587737/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1715922943/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (127275143/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5541987787/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2126587737/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-127275143/625000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-34637423669/10000000000) (-6379763211/2500000000) hT hI2 (by norm_num)
  have e3 := icmul (-784077057/1250000000) (-28974857/78125000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-42946442413/10000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-1461391727/500000000) := iadd (-42946442413/10000000000) (-1461391727/500000000) (iadd (-36673825957/10000000000) (-6379763211/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5147768829/1250000000) (127275143/25000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (1385496947/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-5541987787/5000000000) (-2126587737/2500000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (48303004633/10000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (30997016387/5000000000) := isub (48303004633/10000000000) (30997016387/5000000000) (isub (7959330737/2000000000) (127275143/25000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (784077057/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-34637423669/10000000000) (-6379763211/2500000000) hT hi2 (by norm_num)
  have hY := iadd (-34637423669/10000000000) (-24734975787/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-784077057/400000000) (-86924571/78125000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (1385496947/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-5246855843/2500000000) (-86924571/78125000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-629/16) (-36) hm hsq (by norm_num)
  have hwi := imul_nn (3) (25/4) hT h2s (by norm_num)
  have g1 := imul_nx (260773713/39062500) (61648058607/5000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-34637423669/10000000000) (-6379763211/5000000000) hwi hi2 (by norm_num)
  have hZ := iadd (32120646859/10000000000) (13817073849/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-784077057/400000000) (-86924571/156250000) hwi hr2 (by norm_num)
  have g4 := imul_nx (19139289633/1250000000) (217869394877/10000000000) hw hi2 (by norm_num)
  have hZI := isub (-118735660651/5000000000) (-19834686201/1250000000) g3 g4 (by norm_num)
  have hPR2 : (-5848118847/2000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-3651715711/5000000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (43971538789/10000000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (65876182393/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3651715711/5000000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (3651715711/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (43971538789/10000000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (25/4) (9975795/16777216) (3651715711/5000000000) (43971538789/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (25/4) ≤ t) (h4 : t ≤ (13/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25/4) ≤ t ∧ t ≤ (13/2) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp4 rp5 h1 h2
  have hx2 : (4542609/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4724591/1048576) := imul_nn (4542609/1048576) (4724591/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4525/1024) (90991/1048576) (by norm_num) hx2
  have hc2 : (-930792033/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2050949473/10000000000) := cos_encl2 _ (4525/1024) (isub (-930792033/2500000000) (-2050949473/10000000000) (imul_py (-90390749/312500000) (-2881613637/10000000000) pt13.1 hd2.1 (by norm_num)) (imul_nx (-207666041/2500000000) (207666041/2500000000) pt13.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4911767/5000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9285494657/10000000000) := sin_encl2 _ (4525/1024) (iadd (-4911767/5000000) (-9285494657/10000000000) (imul_py (-1196566839/1250000000) (-1907298789/2000000000) pt13.2 hd2.1 (by norm_num)) (imul_nx (-31374911/1250000000) (31374911/1250000000) pt13.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-526535611/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1219501569/10000000000) := imul_px (-526535611/2000000000) (-1219501569/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1389257829/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-690148359/1250000000) := imul_px (-1389257829/2000000000) (-690148359/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1473464389/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8780498431/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1389257829/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-690148359/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp7 rp8 h1 h2
  have hx3 : (7199371/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7487861/1048576) := imul_nn (7199371/1048576) (7487861/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (14343/2048) (144245/1048576) (by norm_num) hx3
  have hc3 : (1634523789/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (8423831249/10000000000) := cos_encl2 _ (14343/2048) (isub (1634523789/2500000000) (8423831249/10000000000) (imul_nn (7445403451/10000000000) (3758261477/5000000000) pt14.1 hd3.1 (by norm_num)) (imul_px (-181461659/2000000000) (181461659/2000000000) pt14.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (5499196209/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7629589287/10000000000) := sin_encl2 _ (14343/2048) (iadd (5499196209/10000000000) (7629589287/10000000000) (imul_nn (6533189791/10000000000) (1319119141/2000000000) pt14.2 hd3.1 (by norm_num)) (imul_px (-516996791/5000000000) (516996791/5000000000) pt14.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (1434102401/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (4863502659/10000000000) := imul_nn (1434102401/5000000000) (4863502659/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2412448977/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2202473357/5000000000) := imul_nn (2412448977/10000000000) (2202473357/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10235526747/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1364400109/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-566730021/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (-558120079/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-1364400109/2000000000) (-1279440843/5000000000) hM hS3 (by norm_num)
  have e2 := imul_px (-7367490273/2500000000) (-6976500987/10000000000) hT hI3 (by norm_num)
  have e3 := icmul (4302307203/5000000000) (14590507977/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-27687347231/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (631890663/1250000000) := iadd (-27687347231/10000000000) (631890663/1250000000) (iadd (-36291961637/10000000000) (-9535382673/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7996505271/1250000000) (17737201417/2000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (279060039/10000000000) (566730021/2500000000) hM hI3 (by norm_num)
  have f3 := icmul (7237346931/10000000000) (6607420071/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (24245140971/5000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (16233920023/2000000000) := isub (24245140971/5000000000) (16233920023/2000000000) (isub (15426280521/2500000000) (44203473523/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-243175133/1000000000) (-448157/6250000) hM hr3 (by norm_num)
  have u2 := imul_nn (7538903053/5000000000) (28632153641/10000000000) hT hi3 (by norm_num)
  have hY := iadd (1580756847/1250000000) (27915102441/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4481570003/2500000000) (7903191821/2500000000) hT hr3 (by norm_num)
  have v2 := imul_py (-2202473357/10000000000) (-150778061/2500000000) hM hi3 (by norm_num)
  have hYI := isub (144760877/78125000) (33815240641/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-3/8) (-1/8) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-341/8) (-627/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (13/4) hT h2s (by norm_num)
  have g1 := imul_py (-5182670021/250000000) (-56198887839/5000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (14316076821/10000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-5182670021/250000000) (-98081698857/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (7903191821/5000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-37552170737/2000000000) (-47268922143/5000000000) hw hi3 (by norm_num)
  have hZI := isub (47268922143/5000000000) (203567237327/10000000000) g3 g4 (by norm_num)
  have hPR2 : (-23701710349/5000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (-1996196859/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (34208712851/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (77559549469/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1996196859/5000000000)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_neg (d := (1996196859/5000000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (34208712851/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (3/4) (13/2) (9686333/16777216) (1996196859/5000000000) (34208712851/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (25/4) ≤ t) (h4 : t ≤ (13/2)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (25/4) ≤ t ∧ t ≤ (13/2) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2 : (4542609/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4724591/1048576) := imul_nn (4542609/1048576) (4724591/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (4525/1024) (90991/1048576) (by norm_num) hx2
  have hc2 : (-930792033/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2050949473/10000000000) := cos_encl2 _ (4525/1024) (isub (-930792033/2500000000) (-2050949473/10000000000) (imul_py (-90390749/312500000) (-2881613637/10000000000) pt13.1 hd2.1 (by norm_num)) (imul_nx (-207666041/2500000000) (207666041/2500000000) pt13.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4911767/5000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9285494657/10000000000) := sin_encl2 _ (4525/1024) (iadd (-4911767/5000000) (-9285494657/10000000000) (imul_py (-1196566839/1250000000) (-1907298789/2000000000) pt13.2 hd2.1 (by norm_num)) (imul_nx (-31374911/1250000000) (31374911/1250000000) pt13.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-553452403/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-256368623/2500000000) := imul_px (-553452403/2500000000) (-256368623/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-2920554917/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4642746221/10000000000) := imul_px (-2920554917/5000000000) (-4642746221/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1946547597/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2243631377/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-2920554917/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4642746221/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul_py (-2243631377/10000000000) (0) hM hS2 (by norm_num)
  have e2 := imul_px (-37967213921/10000000000) (-29017163881/10000000000) hT hI2 (by norm_num)
  have e3 := icmul (-553452403/1250000000) (-256368623/1250000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (-22319232261/5000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (-6213622573/2000000000) := iadd (-22319232261/5000000000) (-6213622573/2000000000) (iadd (-20105422649/5000000000) (-29017163881/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1946547597/400000000) (29167207901/5000000000) hT hS2 (by norm_num)
  have f2 := imul_nx (0) (1460277459/10000000000) hM hI2 (by norm_num)
  have f3 := icmul (-2920554917/2500000000) (-4642746221/5000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (14122226227/2500000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (7001663547/1000000000) := isub (14122226227/2500000000) (7001663547/1000000000) (isub (23601706233/5000000000) (29167207901/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (553452403/10000000000) hM hr2 (by norm_num)
  have u2 := imul_px (-37967213921/10000000000) (-29017163881/10000000000) hT hi2 (by norm_num)
  have hY := iadd (-37967213921/10000000000) (-14231855739/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7194881239/5000000000) (-256368623/400000000) hT hr2 (by norm_num)
  have v2 := imul_nx (0) (1460277459/10000000000) hM hi2 (by norm_num)
  have hYI := isub (-15850039937/10000000000) (-256368623/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-85/2) (-625/16) hm hsq (by norm_num)
  have hwi := imul_nn (25/8) (13/2) hT h2s (by norm_num)
  have g1 := imul_nx (40057597343/10000000000) (9408690851/1000000000) hw hr2 (by norm_num)
  have g2 := imul_px (-37967213921/10000000000) (-725429097/500000000) hwi hi2 (by norm_num)
  have hZ := iadd (1045191711/5000000000) (7957832657/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7194881239/5000000000) (-3204607787/10000000000) hwi hr2 (by norm_num)
  have g4 := imul_nx (181357274257/10000000000) (49649433589/2000000000) hw hi2 (by norm_num)
  have hZI := isub (-262636930423/10000000000) (-46140470511/2500000000) g3 g4 (by norm_num)
  have hPR2 : (-15159754737/5000000000) ≤ PRe2 2 σ t ∧ PRe2 2 σ t ≤ (-1096092787/1250000000) := PRe2_encl 2 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2437515363/500000000) ≤ PIm2 2 σ t ∧ PIm2 2 σ t ≤ (70251577021/10000000000) := PIm2_encl 2 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1096092787/1250000000)^2 ≤ PRe2 2 σ t ^ 2 := sq_lo_neg (d := (1096092787/1250000000)) hPR2 (by norm_num) (by norm_num)
  have hdI : (2437515363/500000000)^2 ≤ PIm2 2 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 2 σ t (3/4) (1) (13/2) (9975795/16777216) (1096092787/1250000000) (2437515363/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (13/2) ≤ t) (h4 : t ≤ (27/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13/2) ≤ t ∧ t ≤ (27/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (4724313/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4906407/1048576) := imul_nn (4724313/1048576) (4906407/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (9405/2048) (91047/1048576) (by norm_num) hx2
  have hc2 : (-1030094849/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-331599363/10000000000) := cos_encl2 _ (9405/2048) (isub (-1030094849/5000000000) (-331599363/10000000000) (imul_py (-599076421/5000000000) (-1193636219/10000000000) pt15.1 hd2.1 (by norm_num)) (imul_nx (-107754607/1250000000) (107754607/1250000000) pt15.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-10031996651/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9786502399/10000000000) := sin_encl2 _ (9405/2048) (iadd (-10031996651/10000000000) (-9786502399/10000000000) (imul_py (-1985592403/2000000000) (-1978107407/2000000000) pt15.2 hd2.1 (by norm_num)) (imul_nx (-26008659/2500000000) (26008659/2500000000) pt15.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-29135489/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-165799641/10000000000) := imul_px (-29135489/200000000) (-165799641/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-3546847267/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-305828127/625000000) := imul_px (-3546847267/5000000000) (-305828127/625000000) hp2 hs2 (by norm_num)
  have hS2 : (170864511/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (9834200359/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-3546847267/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-305828127/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (1871965/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1943971/262144) := imul_nn (1871965/262144) (1943971/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (7453/1024) (36003/262144) (by norm_num) hx3
  have hc3 : (4240496839/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (206123549/312500000) := cos_encl2 _ (7453/1024) (isub (4240496839/10000000000) (206123549/312500000) (imul_nn (539255393/1000000000) (5443896477/10000000000) pt18.1 hd3.1 (by norm_num)) (imul_px (-1152057091/10000000000) (1152057091/10000000000) pt18.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1512308981/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9135992407/10000000000) := sin_encl2 _ (7453/1024) (iadd (1512308981/2000000000) (9135992407/10000000000) (imul_nn (4154606309/5000000000) (4194162347/5000000000) pt18.2 hd3.1 (by norm_num)) (imul_px (-747667713/10000000000) (747667713/10000000000) pt18.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (353374589/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (95204417/250000000) := imul_nn (353374589/2500000000) (95204417/250000000) hp3 hc3 (by norm_num)
  have hi3 : (630128479/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1054933843/2000000000) := imul_nn (630128479/2500000000) (1054933843/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (4978361953/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (13642377039/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2286590309/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (381419183/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-170529713/250000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-7717242293/2500000000) (1287289743/5000000000) hT hI3 (by norm_num)
  have e3 := icmul (1060123767/2500000000) (285613251/250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-1045301957/312500000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (6999554763/5000000000) := iadd (-1045301957/312500000) (6999554763/5000000000) (iadd (-9422539423/2500000000) (1287289743/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (64718705389/10000000000) (46043022507/5000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-23838699/1250000000) (2286590309/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (1890385437/2500000000) (3164801529/2000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (9321621487/2000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (42357606429/5000000000) := isub (9321621487/2000000000) (42357606429/5000000000) (isub (1560802877/250000000) (46138377303/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-95204417/500000000) (0) hM hr3 (by norm_num)
  have u2 := imul_nn (8191670227/5000000000) (17802008601/5000000000) hT hi3 (by norm_num)
  have hY := iadd (7239626057/5000000000) (17802008601/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4593869657/5000000000) (2570519259/1000000000) hT hr3 (by norm_num)
  have v2 := imul_py (-164833413/625000000) (0) hM hi3 (by norm_num)
  have hYI := isub (4593869657/5000000000) (14171263599/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-737/16) (-169/4) hm hsq (by norm_num)
  have hwi := imul_nn (0) (27/4) hT h2s (by norm_num)
  have g1 := imul_py (-175414138323/10000000000) (-59720305541/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (17802008601/5000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-175414138323/10000000000) (-24116288339/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2570519259/1000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-60741112679/2500000000) (-106491712951/10000000000) hw hi3 (by norm_num)
  have hZI := isub (106491712951/10000000000) (134334821653/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-56124286179/10000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (6089586571/10000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (35394946973/10000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (87584388849/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (35394946973/10000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (27/4) (9686333/16777216) (0) (35394946973/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile10 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (27/4) ≤ t) (h4 : t ≤ (7)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (27/4) ≤ t ∧ t ≤ (7) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (2453009/524288) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2544111/524288) := imul_nn (2453009/524288) (2544111/524288) hT hL2 (by norm_num)
  have hd2 := dtrig _ (305/64) (45551/524288) (by norm_num) hx2
  have hc2 : (-337485039/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (174961787/1250000000) := cos_encl2 _ (305/64) (isub (-337485039/10000000000) (174961787/1250000000) (imul_nn (530100483/10000000000) (266054387/5000000000) pt21.1 hd2.1 (by norm_num)) (imul_nx (-433792761/5000000000) (433792761/5000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-501603173/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9901913869/10000000000) := sin_encl2 _ (305/64) (iadd (-501603173/500000000) (-9901913869/10000000000) (imul_py (-4992916489/5000000000) (-9948144351/10000000000) pt21.2 hd2.1 (by norm_num)) (imul_px (-23115241/5000000000) (23115241/5000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (-3728719/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (494866781/5000000000) := imul_px (-3728719/156250000) (494866781/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-283749671/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2475477877/5000000000) := imul_px (-283749671/400000000) (-2475477877/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (152521281/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (5494866781/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-283749671/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2475477877/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (3887691/524288) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (4031925/524288) := imul_nn (3887691/524288) (4031925/524288) hT hL3 (by norm_num)
  have hd3 := dtrig _ (3867/512) (72117/524288) (by norm_num) hx3
  have hc3 : (1625466527/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1070173551/2500000000) := cos_encl2 _ (3867/512) (isub (1625466527/10000000000) (1070173551/2500000000) (imul_nn (1469522723/5000000000) (593423057/2000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-1313578919/10000000000) (1313578919/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (1810239053/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4978902489/5000000000) := sin_encl2 _ (3867/512) (iadd (1810239053/2000000000) (4978902489/5000000000) (imul_nn (9459328683/10000000000) (238741789/250000000) pt22.2 hd3.1 (by norm_num)) (imul_px (-204066709/5000000000) (204066709/5000000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (541821949/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (2471460673/10000000000) := imul_nn (541821949/10000000000) (2471460673/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3017063829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2874571531/5000000000) := imul_nn (3017063829/10000000000) (2874571531/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (10303183933/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2692238847/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-2038338973/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (199546827/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-3365298559/5000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-14268372811/5000000000) (1396827789/2500000000) hT hI3 (by norm_num)
  have e3 := icmul (1625465847/10000000000) (7414382019/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-33641876893/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (520067727/400000000) := iadd (-33641876893/10000000000) (520067727/400000000) (iadd (-1763367137/500000000) (1396827789/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (69546491547/10000000000) (18845671929/2000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-199546827/5000000000) (2038338973/10000000000) hM hI3 (by norm_num)
  have f3 := icmul (9051191487/10000000000) (8623714593/5000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (12565180847/2500000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (21394065453/2500000000) := isub (12565180847/2500000000) (21394065453/2500000000) (isub (33754076287/5000000000) (94627453299/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1235730337/10000000000) (0) hM hr3 (by norm_num)
  have u2 := imul_nn (4073036169/2000000000) (20122000717/5000000000) hT hi3 (by norm_num)
  have hY := iadd (4782362627/2500000000) (20122000717/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (731459631/2000000000) (17300224711/10000000000) hT hr3 (by norm_num)
  have v2 := imul_py (-2874571531/10000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (731459631/2000000000) (10087398121/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-99/2) (-729/16) hm hsq (by norm_num)
  have hwi := imul_nn (0) (7) hT h2s (by norm_num)
  have g1 := imul_py (-61168651657/5000000000) (-24686762551/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (20122000717/5000000000) hwi hi3 (by norm_num)
  have hZ := iadd (-61168651657/5000000000) (15557238883/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (17300224711/10000000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-284582581569/10000000000) (-34366242677/2500000000) hw hi3 (by norm_num)
  have hZI := isub (34366242677/2500000000) (7547070157/250000000) g3 g4 (by norm_num)
  have hPR2 : (-14290534009/2500000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (1934556723/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1759671867/400000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (92133246243/10000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (1759671867/400000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (7) (9686333/16777216) (0) (1759671867/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile11 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (1)) (h3 : (7) ≤ t) (h4 : t ≤ (29/4)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7) ≤ t ∧ t ≤ (29/4) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp16 rp17 h1 h2
  have hx2 : (5087309/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (5269427/1048576) := imul_nn (5087309/1048576) (5269427/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (5057/1024) (91059/1048576) (by norm_num) hx2
  have hc2 : (1386905337/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (3087970111/10000000000) := cos_encl2 _ (5057/1024) (isub (1386905337/10000000000) (3087970111/10000000000) (imul_nn (2233211461/10000000000) (2241663987/10000000000) pt23.1 hd2.1 (by norm_num)) (imul_nx (-211576531/2500000000) (211576531/2500000000) pt23.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (-4970088177/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-190281889/200000000) := sin_encl2 _ (5057/1024) (iadd (-4970088177/5000000000) (-190281889/200000000) (imul_py (-4872754421/5000000000) (-4854380981/5000000000) pt23.2 hd2.1 (by norm_num)) (imul_px (-24333439/1250000000) (24333439/1250000000) pt23.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (693452503/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (2183525121/10000000000) := imul_nn (693452503/10000000000) (2183525121/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1757191941/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-475704609/1000000000) := imul_px (-1757191941/2500000000) (-475704609/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (10693452503/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (12183525121/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1757191941/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-475704609/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp19 rp20 h1 h2
  have hx3 : (8063849/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (8351895/1048576) := imul_nn (8063849/1048576) (8351895/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (16031/2048) (144023/1048576) (by norm_num) hx3
  have hc3 : (-1112099803/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (818226211/5000000000) := cos_encl2 _ (16031/2048) (isub (-1112099803/10000000000) (818226211/5000000000) (imul_nn (13046697/500000000) (263418679/10000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-1373033743/10000000000) (1373033743/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (4933027647/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (10032710757/10000000000) := sin_encl2 _ (16031/2048) (iadd (4933027647/5000000000) (10032710757/10000000000) (imul_nn (9902236123/10000000000) (1249566241/1250000000) pt24.2 hd3.1 (by norm_num)) (imul_px (-36180829/10000000000) (36180829/10000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (-160517827/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (944806523/10000000000) := imul_px (-160517827/2500000000) (944806523/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (131547349/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5792389947/10000000000) := imul_nn (131547349/400000000) (5792389947/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (2010276239/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3282082911/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (-3740084039/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1035343857/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul_py (-3282082911/5000000000) (0) hM hS3 (by norm_num)
  have e2 := imul_px (-27115609283/10000000000) (1876560741/2500000000) hT hI3 (by norm_num)
  have e3 := icmul (-481553481/2500000000) (2834419569/10000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (-35605989029/10000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (10340662533/10000000000) := iadd (-35605989029/10000000000) (10340662533/10000000000) (iadd (-6735955021/2000000000) (1876560741/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14071933673/2000000000) (95180404419/10000000000) hT hS3 (by norm_num)
  have f2 := imul_nx (-517671929/10000000000) (93502101/500000000) hM hI3 (by norm_num)
  have f3 := icmul (394642047/400000000) (17377169841/10000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (6389057063/1250000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (85832025173/10000000000) := isub (6389057063/1250000000) (85832025173/10000000000) (isub (13697925269/2000000000) (23924519087/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-236201631/5000000000) (160517827/5000000000) hM hr3 (by norm_num)
  have u2 := imul_nn (920831443/400000000) (10498706779/2500000000) hT hi3 (by norm_num)
  have hY := iadd (22548382813/10000000000) (4231586277/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4655016983/10000000000) (1712461823/2500000000) hT hr3 (by norm_num)
  have v2 := imul_py (-1448097487/5000000000) (0) hM hi3 (by norm_num)
  have hYI := isub (-4655016983/10000000000) (4873021133/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/2) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-849/16) (-49) hm hsq (by norm_num)
  have hwi := imul_nn (0) (29/4) hT h2s (by norm_num)
  have g1 := imul_nx (-50133796127/10000000000) (34069908781/10000000000) hw hr3 (by norm_num)
  have g2 := imul_nn (0) (10498706779/2500000000) hwi hi3 (by norm_num)
  have hZ := iadd (-50133796127/10000000000) (76064735897/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4655016983/10000000000) (1712461823/2500000000) hwi hr3 (by norm_num)
  have g4 := imul_py (-307358691563/10000000000) (-6445820101/400000000) hw hi3 (by norm_num)
  have hZI := isub (78245242771/5000000000) (62841707771/2000000000) g3 g4 (by norm_num)
  have hPR2 : (-29078262931/5000000000) ≤ PRe2 3 σ t ∧ PRe2 3 σ t ≤ (589690229/5000000000) := PRe2_encl 3 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (25293196651/5000000000) ≤ PIm2 3 σ t ∧ PIm2 3 σ t ≤ (48443774317/5000000000) := PIm2_encl 3 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 3 σ t ^ 2 := sq_lo_zero
  have hdI : (25293196651/5000000000)^2 ≤ PIm2 3 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 3 σ t (1/2) (1) (29/4) (9686333/16777216) (0) (25293196651/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

end RB2_G3_c2
end EM

#print axioms EM.RB2_G3_c2.tile0
#print axioms EM.RB2_G3_c2.tile1
#print axioms EM.RB2_G3_c2.tile2
#print axioms EM.RB2_G3_c2.tile3
#print axioms EM.RB2_G3_c2.tile4
#print axioms EM.RB2_G3_c2.tile5
#print axioms EM.RB2_G3_c2.tile6
#print axioms EM.RB2_G3_c2.tile7
#print axioms EM.RB2_G3_c2.tile8
#print axioms EM.RB2_G3_c2.tile9
#print axioms EM.RB2_G3_c2.tile10
#print axioms EM.RB2_G3_c2.tile11
