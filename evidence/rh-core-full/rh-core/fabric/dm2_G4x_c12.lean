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

-- @@PRELUDE_END

namespace EM
namespace RB2_G4x_c12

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

theorem pt0 : ((-4820140467/5000000000) ≤ Real.cos (5883/2048) ∧ Real.cos (5883/2048) ≤ (-9640280933/10000000000)) ∧ ((2658003673/10000000000) ≤ Real.sin (5883/2048) ∧ Real.sin (5883/2048) ≤ (1329001837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 8 8 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (2286961/4194304) :=
  rpow_hi 2 (by norm_num) (7/8) 7 8 (2286961/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1829111409/5000000000) ≤ Real.cos (249/128) ∧ Real.cos (249/128) ≤ (-3658222817/10000000000)) ∧ ((4653423627/5000000000) ≤ Real.sin (249/128) ∧ Real.sin (249/128) ≤ (1861369451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 8 8 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (6415625/16777216) :=
  rpow_hi 3 (by norm_num) (7/8) 7 8 (6415625/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((8587003293/10000000000) ≤ Real.cos (5883/1024) ∧ Real.cos (5883/1024) ≤ (4293501647/5000000000)) ∧ ((-1281195107/2500000000) ≤ Real.sin (5883/1024) ∧ Real.sin (5883/1024) ≤ (-5124780427/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 8 8 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (4987899/16777216) :=
  rpow_hi 4 (by norm_num) (7/8) 7 8 (4987899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-7438895091/10000000000) ≤ Real.cos (4935/2048) ∧ Real.cos (4935/2048) ≤ (-743889509/1000000000)) ∧ ((835378281/1250000000) ≤ Real.sin (4935/2048) ∧ Real.sin (4935/2048) ≤ (6683026249/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 8 8 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (1025797/4194304) :=
  rpow_hi 5 (by norm_num) (7/8) 7 8 (1025797/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-9829271101/10000000000) ≤ Real.cos (6055/2048) ∧ Real.cos (6055/2048) ≤ (-98292711/100000000)) ∧ ((1839953703/10000000000) ≤ Real.sin (6055/2048) ∧ Real.sin (6055/2048) ≤ (229994213/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt13 : ((-4858441221/10000000000) ≤ Real.cos (133/64) ∧ Real.cos (133/64) ≤ (-242922061/500000000)) ∧ ((8740454731/10000000000) ≤ Real.sin (133/64) ∧ Real.sin (133/64) ≤ (2185113683/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt14 : ((9322914073/10000000000) ≤ Real.cos (6055/1024) ∧ Real.cos (6055/1024) ≤ (4661457037/5000000000)) ∧ ((-3617080753/10000000000) ≤ Real.sin (6055/1024) ∧ Real.sin (6055/1024) ≤ (-226067547/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt15 : ((-4295979143/5000000000) ≤ Real.cos (2667/1024) ∧ Real.cos (2667/1024) ≤ (-1718391657/2000000000)) ∧ ((319779299/625000000) ≤ Real.sin (2667/1024) ∧ Real.sin (2667/1024) ≤ (1023293757/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt16 : ((3167290383/10000000000) ≤ Real.cos (10311/2048) ∧ Real.cos (10311/2048) ≤ (197955649/625000000)) ∧ ((-4742580301/5000000000) ≤ Real.sin (10311/2048) ∧ Real.sin (10311/2048) ≤ (-9485160601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp17 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 8 8 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp18 : (((6:ℕ)):ℝ)^(-((7/8):ℝ)) ≤ (3498145/16777216) :=
  rpow_hi 6 (by norm_num) (7/8) 7 8 (3498145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt19 : ((-4955972781/5000000000) ≤ Real.cos (3081/1024) ∧ Real.cos (3081/1024) ≤ (-9911945561/10000000000)) ∧ ((264827127/2000000000) ≤ Real.sin (3081/1024) ∧ Real.sin (3081/1024) ≤ (331033909/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp20 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp21 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt22 : ((-5566405911/10000000000) ≤ Real.cos (2213/1024) ∧ Real.cos (2213/1024) ≤ (-556640591/1000000000)) ∧ ((1661506849/2000000000) ≤ Real.sin (2213/1024) ∧ Real.sin (2213/1024) ≤ (4153767123/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp23 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp24 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt25 : ((1206326691/1250000000) ≤ Real.cos (12325/2048) ∧ Real.cos (12325/2048) ≤ (9650613529/10000000000)) ∧ ((-2620240167/10000000000) ≤ Real.sin (12325/2048) ∧ Real.sin (12325/2048) ≤ (-1310120083/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp26 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp27 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt28 : ((-9149071699/10000000000) ≤ Real.cos (5583/2048) ∧ Real.cos (5583/2048) ≤ (-4574535849/5000000000)) ∧ ((4036643043/10000000000) ≤ Real.sin (5583/2048) ∧ Real.sin (5583/2048) ≤ (1009160761/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp29 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp30 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt31 : ((2210870543/5000000000) ≤ Real.cos (10589/2048) ∧ Real.cos (10589/2048) ≤ (4421741087/10000000000)) ∧ ((-8969292379/10000000000) ≤ Real.sin (10589/2048) ∧ Real.sin (10589/2048) ≤ (-4484646189/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp32 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt34 : ((5787401997/10000000000) ≤ Real.cos (1953/2048) ∧ Real.cos (1953/2048) ≤ (2893700999/5000000000)) ∧ ((8155119749/10000000000) ≤ Real.sin (1953/2048) ∧ Real.sin (1953/2048) ≤ (32620479/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp35 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt37 : ((-9218611209/10000000000) ≤ Real.cos (5619/2048) ∧ Real.cos (5619/2048) ≤ (-1152326401/1250000000)) ∧ ((3875204173/10000000000) ≤ Real.sin (5619/2048) ∧ Real.sin (5619/2048) ≤ (1937602087/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp38 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt40 : ((-1899254333/5000000000) ≤ Real.cos (8853/2048) ∧ Real.cos (8853/2048) ≤ (-759701733/2000000000)) ∧ ((-9250477389/10000000000) ≤ Real.sin (8853/2048) ∧ Real.sin (8853/2048) ≤ (-2312619347/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((2134136987/2500000000) ≤ Real.cos (5873/1024) ∧ Real.cos (5873/1024) ≤ (8536547949/10000000000)) ∧ ((-2604196091/5000000000) ≤ Real.sin (5873/1024) ∧ Real.sin (5873/1024) ≤ (-5208392181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-1987512101/2000000000) ≤ Real.cos (6205/2048) ∧ Real.cos (6205/2048) ≤ (-1242195063/1250000000)) ∧ ((223149387/2000000000) ≤ Real.sin (6205/2048) ∧ Real.sin (6205/2048) ≤ (139468367/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-5843086529/10000000000) ≤ Real.cos (4495/2048) ∧ Real.cos (4495/2048) ≤ (-91298227/156250000)) ∧ ((405765757/500000000) ≤ Real.sin (4495/2048) ∧ Real.sin (4495/2048) ≤ (8115315141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((4876051693/5000000000) ≤ Real.cos (12411/2048) ∧ Real.cos (12411/2048) ≤ (9752103387/10000000000)) ∧ ((-2212799031/10000000000) ≤ Real.sin (12411/2048) ∧ Real.sin (12411/2048) ≤ (-221279903/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-9335190721/10000000000) ≤ Real.cos (5683/2048) ∧ Real.cos (5683/2048) ≤ (-29172471/31250000)) ∧ ((3585277423/10000000000) ≤ Real.sin (5683/2048) ∧ Real.sin (5683/2048) ≤ (224079839/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((4901138791/10000000000) ≤ Real.cos (2675/512) ∧ Real.cos (2675/512) ≤ (612642349/1250000000)) ∧ ((-8716584111/10000000000) ≤ Real.sin (2675/512) ∧ Real.sin (2675/512) ≤ (-871658411/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((5295763157/10000000000) ≤ Real.cos (1037/1024) ∧ Real.cos (1037/1024) ≤ (2647881579/5000000000)) ∧ ((8482622977/10000000000) ≤ Real.sin (1037/1024) ∧ Real.sin (1037/1024) ≤ (4241311489/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-9444260801/10000000000) ≤ Real.cos (1437/512) ∧ Real.cos (1437/512) ≤ (-5902663/6250000)) ∧ ((410904831/1250000000) ≤ Real.sin (1437/512) ∧ Real.sin (1437/512) ≤ (3287238649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-1588149149/5000000000) ≤ Real.cos (8989/2048) ∧ Real.cos (8989/2048) ≤ (-3176298297/10000000000)) ∧ ((-4741073959/5000000000) ≤ Real.sin (8989/2048) ∧ Real.sin (8989/2048) ≤ (-9482147917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((887687603/1000000000) ≤ Real.cos (743/128) ∧ Real.cos (743/128) ≤ (8876876031/10000000000)) ∧ ((-4604462177/10000000000) ≤ Real.sin (743/128) ∧ Real.sin (743/128) ≤ (-143889443/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1683/128) ≤ t) (h4 : t ≤ (3397/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1683/128) ≤ t ∧ t ≤ (3397/256) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (583283352440410281/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1177310486182576549/128000000000000000) := imul_nn (583283352440410281/64000000000000000) (1177310486182576549/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (742015/262144) (764033/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (5883/2048) (11009/262144) (by norm_num) hx2
  have hc2r : (-9751906463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4760077147/5000000000) := cos_encl2 _ (5883/2048) (isub (-9751906463/10000000000) (-4760077147/5000000000) (imul_py (-4820140467/5000000000) (-9631779823/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-111625529/10000000000) (111625529/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (4501613/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1531428467/5000000000) := sin_encl2 _ (5883/2048) (iadd (4501613/20000000) (1531428467/5000000000) (imul_nn (33195747/125000000) (1329001837/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-20242663/500000000) (20242663/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9751906463/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4760077147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (4501613/20000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1531428467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-531726593/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1190019003/2500000000) := imul_px (-531726593/1000000000) (-1190019003/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (1125402981/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1670034971/10000000000) := imul_nn (1125402981/10000000000) (1670034971/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (468273407/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1309980997/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1125402981/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1670034971/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (924482240913430287/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3731985944608589603/256000000000000000) := imul_nn (924482240913430287/64000000000000000) (3731985944608589603/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (7695/4096) (8241/4096) hx3r (by norm_num)
  have hd3 := dtrig _ (249/128) (273/4096) (by norm_num) hx3
  have hc3r : (-267407989/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-605958479/2000000000) := cos_encl2 _ (249/128) (isub (-267407989/625000000) (-605958479/2000000000) (imul_py (-1829111409/5000000000) (-3650097401/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-310152503/5000000000) (310152503/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (565147093/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910133847/2000000000) := sin_encl2 _ (249/128) (iadd (565147093/625000000) (1910133847/2000000000) (imul_nn (2321543867/2500000000) (1861369451/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-12191099/500000000) (12191099/500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-267407989/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-605958479/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (565147093/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1910133847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1636113529/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-126241297/1250000000) := imul_px (-1636113529/10000000000) (-126241297/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (3014116571/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (228261621/625000000) := imul_nn (3014116571/10000000000) (228261621/625000000) hp3 hs3 (by norm_num)
  have hS3 : (3046620541/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1057498403/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (64679993/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5322220907/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1166566704881603157/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (235462097236364483/12800000000000000) := imul_nn (1166566704881603157/64000000000000000) (235462097236364483/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (742015/131072) (764033/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (5883/1024) (11009/131072) (by norm_num) hx4
  have hc4r : (8126273531/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (72139551/80000000) := cos_encl2 _ (5883/1024) (isub (8126273531/10000000000) (72139551/80000000) (imul_nn (66849329/78125000) (4293501647/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-430440581/10000000000) (430440581/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-5846020047/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548183003/1250000000) := sin_encl2 _ (5883/1024) (iadd (-5846020047/10000000000) (-548183003/1250000000) (imul_py (-1281195107/2500000000) (-5106703643/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-721239619/10000000000) (721239619/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (8126273531/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (72139551/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-5846020047/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-548183003/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1015783707/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2680903631/10000000000) := imul_nn (1015783707/5000000000) (2680903631/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1738033149/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1096365483/10000000000) := imul_px (-1738033149/10000000000) (-1096365483/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1015637591/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6910897243/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2401486403/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (66028991/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2708684006625020061/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (546726058854166103/25600000000000000) := imul_nn (2708684006625020061/128000000000000000) (546726058854166103/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2424345/1048576) (2629095/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (4935/2048) (102375/1048576) (by norm_num) hx5
  have hc5r : (-4045687519/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1687740261/2500000000) := cos_encl2 _ (4935/2048) (isub (-4045687519/5000000000) (-1687740261/2500000000) (imul_py (-7438895091/10000000000) (-7403440991/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-652479947/10000000000) (652479947/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5924897411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7409303491/10000000000) := sin_encl2 _ (4935/2048) (iadd (5924897411/10000000000) (7409303491/10000000000) (imul_nn (6651174653/10000000000) (6683026249/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-363138621/5000000000) (363138621/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4045687519/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1687740261/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5924897411/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (7409303491/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1978900013/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1350191323/10000000000) := imul_px (-1978900013/10000000000) (-1350191323/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (236995741/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (906043207/5000000000) := imul_nn (236995741/2000000000) (906043207/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1549643971/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8688603/15625000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (896616277/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3018970919/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-8688603/125000000) (0) hM hS5 (by norm_num)
  have e2 := imul_nn (23578206159/5000000000) (40060328953/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (-1978900013/2000000000) (-1350191323/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (36566824013/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (73369701291/10000000000) := iadd (36566824013/10000000000) (73369701291/10000000000) (iadd (23230662039/5000000000) (40060328953/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40750793799/10000000000) (36893980489/5000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-75474273/1000000000) (0) hM hI5 (by norm_num)
  have f3 := icmul (236995741/400000000) (906043207/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (31690361729/10000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (68617810183/10000000000) := isub (31690361729/10000000000) (68617810183/10000000000) (isub (40750793799/10000000000) (18635675927/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (123681251/5000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (15580618441/10000000000) (24045537299/10000000000) hT hi5 (by norm_num)
  have hY := iadd (15580618441/10000000000) (24292899801/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6564768891/2500000000) (-17752906223/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-113255401/5000000000) (0) hM hi5 (by norm_num)
  have hYI := isub (-6564768891/2500000000) (-17526395421/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-440513648987/2500000000) (-864407043457/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5049/512) (3397/256) hT h2s (by norm_num)
  have g1 := imul_nx (233422977923/10000000000) (348692986283/10000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (11685463831/10000000000) (24045537299/10000000000) hwi hi5 (by norm_num)
  have hZ := iadd (122554220877/5000000000) (186369261791/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6564768891/2500000000) (-13314679667/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-63859903881/2000000000) (-204860787789/10000000000) hw hi5 (by norm_num)
  have hZI := isub (7144068489/400000000) (152992419869/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28505514807/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (35895850399/5000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21715127321/5000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (43423547647/5000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28505514807/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21715127321/5000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (7/8) (1) (3397/256) (1025797/4194304) (28505514807/10000000000) (21715127321/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (7/8) ≤ σ) (h2 : σ ≤ (1)) (h3 : (3397/256) ≤ t) (h4 : t ≤ (857/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3397/256) ≤ t ∧ t ≤ (857/64) := ⟨h3, h4⟩
  have hM : (-1/8) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2286961/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1177310486179485279/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (297013566870317369/32000000000000000) := imul_nn (1177310486179485279/128000000000000000) (297013566870317369/32000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3056129/1048576) (3144191/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6055/2048) (44031/1048576) (by norm_num) hx2
  have hc2r : (-2476633257/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4871671687/5000000000) := cos_encl2 _ (6055/2048) (isub (-2476633257/2500000000) (-4871671687/5000000000) (imul_py (-9829271101/10000000000) (-9820605301/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-77261927/10000000000) (77261927/10000000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1425588319/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1126348463/5000000000) := sin_encl2 _ (6055/2048) (iadd (1425588319/10000000000) (1126348463/5000000000) (imul_nn (1838331541/10000000000) (229994213/1250000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-206371611/5000000000) (206371611/5000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2476633257/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4871671687/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1425588319/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1126348463/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2700788341/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-194866821/400000000) := imul_px (-2700788341/5000000000) (-194866821/400000000) hp2 hc2 (by norm_num)
  have hi2 : (712793989/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (153536499/1250000000) := imul_nn (712793989/10000000000) (153536499/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (2299211659/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (205133179/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (712793989/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (153536499/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (6415625/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1865992972301201833/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (941510731389332143/64000000000000000) := imul_nn (1865992972301201833/128000000000000000) (941510731389332143/64000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (263653/131072) (281115/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (133/64) (8731/131072) (by norm_num) hx3
  have hc3r : (-2720331261/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4265441003/10000000000) := cos_encl2 _ (133/64) (isub (-2720331261/5000000000) (-4265441003/10000000000) (imul_py (-4858441221/10000000000) (-151489447/312500000) pt13.1 hd3.1 (by norm_num)) (imul_px (-582221301/10000000000) (582221301/10000000000) pt13.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4198715763/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9064086403/10000000000) := sin_encl2 _ (133/64) (iadd (4198715763/5000000000) (9064086403/10000000000) (imul_nn (8721063197/10000000000) (2185113683/2500000000) pt13.2 hd3.1 (by norm_num)) (imul_nx (-323631671/10000000000) (323631671/10000000000) pt13.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2720331261/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4265441003/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4198715763/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9064086403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2080515057/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-710906537/5000000000) := imul_px (-2080515057/10000000000) (-710906537/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1399571337/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (69322323/200000000) := imul_nn (1399571337/5000000000) (69322323/200000000) hp3 hs3 (by norm_num)
  have hS3 : (2517908261/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3706516401/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3511936663/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2347204071/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4987899/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2354620972360550163/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (59402713374025423/3200000000000000) := imul_nn (2354620972360550163/128000000000000000) (59402713374025423/3200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3056129/524288) (3144191/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (6055/1024) (44031/524288) (by norm_num) hx4
  have hc4r : (1123283149/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4813342721/5000000000) := cos_encl2 _ (6055/1024) (isub (1123283149/1250000000) (4813342721/5000000000) (imul_nn (116125457/125000000) (4661457037/5000000000) pt14.1 hd4.1 (by norm_num)) (imul_nx (-37971421/1250000000) (37971421/1250000000) pt14.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4400042083/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2821363687/10000000000) := sin_encl2 _ (6055/1024) (iadd (-4400042083/10000000000) (-2821363687/10000000000) (imul_py (-3617080753/10000000000) (-3604325017/10000000000) pt14.2 hd4.1 (by norm_num)) (imul_px (-78296133/1000000000) (78296133/1000000000) pt14.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1123283149/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4813342721/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4400042083/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2821363687/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1123282613/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (178877021/625000000) := imul_nn (1123282613/5000000000) (178877021/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-1308141083/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-141068117/2000000000) := imul_px (-1308141083/10000000000) (-141068117/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (4764473487/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (6568548737/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (110189779/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3989067557/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1025797/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5467260588535468299/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (137928829095678643/6400000000000000) := imul_nn (5467260588535468299/256000000000000000) (137928829095678643/6400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2628705/1048576) (2833311/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2667/1024) (102303/1048576) (by norm_num) hx5
  have hc5r : (-1818228027/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8051884367/10000000000) := cos_encl2 _ (2667/1024) (isub (-1818228027/2000000000) (-8051884367/10000000000) (imul_py (-4295979143/5000000000) (-1068883277/1250000000) pt15.1 hd5.1 (by norm_num)) (imul_px (-499181849/10000000000) (499181849/10000000000) pt15.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4253854143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5954732401/10000000000) := sin_encl2 _ (2667/1024) (iadd (4253854143/10000000000) (5954732401/10000000000) (imul_nn (5092117759/10000000000) (1023293757/2000000000) pt15.2 hd5.1 (by norm_num)) (imul_nx (-13097869/156250000) (13097869/156250000) pt15.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1818228027/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-8051884367/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4253854143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (5954732401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2223411627/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1610375817/10000000000) := imul_px (-2223411627/10000000000) (-1610375817/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (85077027/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (58253733/400000000) := imul_nn (85077027/1000000000) (58253733/400000000) hp5 hs5 (by norm_num)
  have hS5 : (127053093/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (123954323/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (61091317/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2722705441/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3498145/16777216) := rpow_mid 6 (by norm_num) rp17 rp18 h1 h2
  have hx6r : (6086606916964530037/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (307107573025841173/12800000000000000) := imul_nn (6086606916964530037/256000000000000000) (307107573025841173/12800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5165399/1048576) (5393065/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10311/2048) (113833/1048576) (by norm_num) hx6
  have hc6r : (2118921503/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2098497853/5000000000) := cos_encl2 _ (10311/2048) (isub (2118921503/10000000000) (2098497853/5000000000) (imul_nn (125945073/400000000) (197955649/625000000) pt16.1 hd6.1 (by norm_num)) (imul_nx (-514852661/5000000000) (514852661/5000000000) pt16.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4914500203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9085428593/10000000000) := sin_encl2 _ (10311/2048) (iadd (-4914500203/5000000000) (-9085428593/10000000000) (imul_py (-4742580301/5000000000) (-9429268397/10000000000) pt16.2 hd6.1 (by norm_num)) (imul_px (-85959951/2500000000) (85959951/2500000000) pt16.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2118921503/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2098497853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4914500203/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9085428593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (353153247/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (875097487/10000000000) := imul_nn (353153247/10000000000) (875097487/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2049402513/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-757118327/5000000000) := imul_px (-2049402513/10000000000) (-757118327/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2894215107/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (5833270407/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1005163337/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (982793557/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-729158801/10000000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (13338046311/10000000000) (52640879897/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (1059459741/5000000000) (2625292461/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (920487937/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (57891464819/10000000000) := iadd (920487937/625000000) (57891464819/10000000000) (iadd (1260888751/1000000000) (52640879897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19202438903/5000000000) (2440973017/312500000) hT hS6 (by norm_num)
  have f2 := imul_py (-491396779/10000000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-6148207539/5000000000) (-2271354981/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (4749029773/1000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (90898948401/10000000000) := isub (4749029773/1000000000) (90898948401/10000000000) (isub (19202438903/5000000000) (78602533323/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (7/8) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (3/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-54693593/5000000000) (0) hM hr6 (by norm_num)
  have u2 := imul_px (-13721390263/5000000000) (-100466053/50000000) hT hi6 (by norm_num)
  have hY := iadd (-861005241/312500000) (-100466053/50000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4686178047/10000000000) (11718102287/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (0) (51235063/2000000000) hM hi6 (by norm_num)
  have hYI := isub (1107500683/2500000000) (11718102287/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/8) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1794338378907/10000000000) (-1760804595947/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10191/1024) (857/64) hT h2s (by norm_num)
  have g1 := imul_py (-157022100621/10000000000) (-62183386039/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-13721390263/5000000000) (-301398159/200000000) hwi hi6 (by norm_num)
  have hZ := iadd (-184464881147/10000000000) (-77253293989/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (702926707/2000000000) (11718102287/10000000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (266627485971/10000000000) (367732158291/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-91054381189/2500000000) (-63727345921/2500000000) g3 g4 (by norm_num)
  have hPR2 : (22212400053/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (70594586259/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (36572669853/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (85143538929/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22212400053/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (36572669853/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (7/8) (1) (857/64) (3498145/16777216) (22212400053/10000000000) (36572669853/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (857/64) ≤ t) (h4 : t ≤ (13743/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (857/64) ≤ t ∧ t ≤ (13743/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2r : (297013566869537499/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4762960851223770831/512000000000000000) := imul_nn (297013566869537499/32000000000000000) (4762960851223770831/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (785935/262144) (791537/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3081/1024) (2801/262144) (by norm_num) hx2
  have hc2r : (-2481523477/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948615699/5000000000) := cos_encl2 _ (3081/1024) (isub (-2481523477/2500000000) (-4948615699/5000000000) (imul_py (-4955972781/5000000000) (-309730617/312500000) pt19.1 hd2.1 (by norm_num)) (imul_px (-7074173/5000000000) (7074173/5000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (243630247/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (44688889/312500000) := sin_encl2 _ (3081/1024) (iadd (243630247/2000000000) (44688889/312500000) (imul_nn (1324060047/10000000000) (331033909/2500000000) pt19.2 hd2.1 (by norm_num)) (imul_nx (-26477203/2500000000) (26477203/2500000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2481523477/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948615699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (243630247/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44688889/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-438675623/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-428027293/625000000) := imul_px (-438675623/625000000) (-428027293/625000000) hp2 hc2 (by norm_num)
  have hi2 : (842905583/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (202238873/2000000000) := imul_nn (842905583/10000000000) (202238873/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (186324377/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (196972707/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (842905583/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (202238873/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3r : (470755365693885773/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15098228683178053257/1024000000000000000) := imul_nn (470755365693885773/32000000000000000) (15098228683178053257/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2248429/1048576) (2283795/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2213/1024) (17683/1048576) (by norm_num) hx3
  have hc3r : (-2853251349/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1356379403/2500000000) := cos_encl2 _ (2213/1024) (isub (-2853251349/5000000000) (-1356379403/2500000000) (imul_py (-5566405911/10000000000) (-5565614399/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-140096787/10000000000) (140096787/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8212482077/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (840140513/1000000000) := sin_encl2 _ (2213/1024) (iadd (8212482077/10000000000) (840140513/1000000000) (imul_nn (8306352961/10000000000) (4153767123/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_nx (-23467721/2500000000) (23467721/2500000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2853251349/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1356379403/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8212482077/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (840140513/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3294651831/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3026707157/10000000000) := imul_px (-3294651831/10000000000) (-3026707157/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2290728743/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4850554929/10000000000) := imul_nn (2290728743/5000000000) (4850554929/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-313461799/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (24971231/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5424363069/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2930874647/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp26 rp27 h1 h2
  have hx4r : (594027133739473503/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (952592170244143977/51200000000000000) := imul_nn (594027133739473503/32000000000000000) (952592170244143977/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6288285/1048576) (6332515/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12325/2048) (22115/1048576) (by norm_num) hx4
  have hc4r : (959320499/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2426468931/2500000000) := cos_encl2 _ (12325/2048) (isub (959320499/1000000000) (2426468931/2500000000) (imul_nn (1929693437/2000000000) (9650613529/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_nx (-11052439/2000000000) (11052439/2000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-564755301/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1208060537/5000000000) := sin_encl2 _ (12325/2048) (iadd (-564755301/2000000000) (-1208060537/5000000000) (imul_py (-2620240167/10000000000) (-654914353/2500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-101768169/5000000000) (101768169/5000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (959320499/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2426468931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-564755301/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1208060537/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (17942347/39062500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (242646951/500000000) := imul_nn (17942347/39062500) (242646951/500000000) hp4 hc4 (by norm_num)
  have hi4 : (-141188859/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1156842367/10000000000) := imul_px (-141188859/1000000000) (-1156842367/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4279779033/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (199111807/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4012474479/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4704906927/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp29 rp30 h1 h2
  have hx5r : (1379288290955224119/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2211850523059406757/102400000000000000) := imul_nn (1379288290955224119/64000000000000000) (2211850523059406757/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1416415/524288) (1442081/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5583/2048) (12833/524288) (by norm_num) hx5
  have hc5r : (-9247876631/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2261881513/2500000000) := cos_encl2 _ (5583/2048) (isub (-9247876631/10000000000) (-2261881513/2500000000) (imul_py (-9149071699/10000000000) (-1143291373/1250000000) pt28.1 hd5.1 (by norm_num)) (imul_px (-24701233/2500000000) (24701233/2500000000) pt28.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476436493/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2130292459/5000000000) := sin_encl2 _ (5583/2048) (iadd (476436493/1250000000) (2130292459/5000000000) (imul_nn (2017716909/5000000000) (1009160761/2500000000) pt28.2 hd5.1 (by norm_num)) (imul_nx (-111970937/5000000000) (111970937/5000000000) pt28.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9247876631/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2261881513/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476436493/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2130292459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1033944441/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3847705767/10000000000) := imul_px (-1033944441/2500000000) (-3847705767/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1620940293/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (23817403/125000000) := imul_nn (1620940293/10000000000) (23817403/125000000) hp5 hs5 (by norm_num)
  have hS5 : (144001269/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (17657647/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1408353693/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6610299167/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (1535537865127642697/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4924830077122678227/204800000000000000) := imul_nn (1535537865127642697/64000000000000000) (4924830077122678227/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2696529/524288) (2725039/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10589/2048) (14255/524288) (by norm_num) hx6
  have hc6r : (4176238311/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4665609463/10000000000) := cos_encl2 _ (10589/2048) (isub (4176238311/10000000000) (4665609463/10000000000) (imul_nn (4420106687/10000000000) (4421741087/10000000000) pt31.1 hd6.1 (by norm_num)) (imul_nx (-30483547/1250000000) (30483547/1250000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-142023691/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8845753233/10000000000) := sin_encl2 _ (10589/2048) (iadd (-142023691/156250000) (-8845753233/10000000000) (imul_py (-8969292379/10000000000) (-4482988539/5000000000) pt31.2 hd6.1 (by norm_num)) (imul_px (-24044769/2000000000) (24044769/2000000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4176238311/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4665609463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-142023691/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8845753233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1612101077/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1904727713/10000000000) := imul_nn (1612101077/10000000000) (1904727713/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3710780679/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-85365389/250000000) := imul_px (-3710780679/10000000000) (-85365389/250000000) hp6 hs6 (by norm_num)
  have hS6 : (878051173/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3034817121/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1922634093/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3195683607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp35 rp36 h1 h2
  have hx7r : (1667644997739602803/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6685660794619852893/256000000000000000) := imul_nn (1667644997739602803/64000000000000000) (6685660794619852893/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (968989/1048576) (1030883/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1953/2048) (30947/1048576) (by norm_num) hx7
  have hc7r : (2772098247/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (94188859/156250000) := cos_encl2 _ (1953/2048) (isub (2772098247/5000000000) (94188859/156250000) (imul_nn (90388773/156250000) (2893700999/5000000000) pt34.1 hd7.1 (by norm_num)) (imul_px (-120342489/5000000000) (120342489/5000000000) pt34.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7980762363/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (520370339/625000000) := sin_encl2 _ (1953/2048) (iadd (7980762363/10000000000) (520370339/625000000) (imul_nn (8151568037/10000000000) (32620479/40000000) pt34.2 hd7.1 (by norm_num)) (imul_px (-85402837/5000000000) (85402837/5000000000) pt34.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2772098247/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (94188859/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7980762363/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (520370339/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1971878123/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2278403579/10000000000) := imul_nn (1971878123/10000000000) (2278403579/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (709619993/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (629381041/2000000000) := imul_nn (709619993/2500000000) (629381041/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (3727980469/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (53132207/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (952222813/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1585647203/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp38 rp39 h1 h2
  have hx8r : (1782081401218818157/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28577765107318231161/1024000000000000000) := imul_nn (1782081401218818157/64000000000000000) (28577765107318231161/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (88869/32768) (90939/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (5619/2048) (1035/32768) (by norm_num) hx8
  have hc8r : (-467050611/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1818322339/2000000000) := cos_encl2 _ (5619/2048) (isub (-467050611/500000000) (-1818322339/2000000000) (imul_py (-9218611209/10000000000) (-4607006353/5000000000) pt37.1 hd8.1 (by norm_num)) (imul_px (-122401011/10000000000) (122401011/10000000000) pt37.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (716418977/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4166380401/10000000000) := sin_encl2 _ (5619/2048) (iadd (716418977/2000000000) (4166380401/10000000000) (imul_nn (484158889/1250000000) (1937602087/5000000000) pt37.2 hd8.1 (by norm_num)) (imul_nx (-291176227/10000000000) (291176227/10000000000) pt37.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-467050611/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1818322339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (716418977/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4166380401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1651273939/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-602426593/2000000000) := imul_px (-1651273939/5000000000) (-602426593/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1186780347/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1473038513/10000000000) := imul_nn (1186780347/10000000000) (1473038513/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (425432591/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (460217547/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1486973603/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (312625093/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp41 rp42 h1 h2
  have hx9r : (470755365694084597/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30196457366343916473/1024000000000000000) := imul_nn (470755365694084597/16000000000000000) (30196457366343916473/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4497831/1048576) (4567641/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (8853/2048) (34905/1048576) (by norm_num) hx9
  have hc9r : (-256652411/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109014819/312500000) := cos_encl2 _ (8853/2048) (isub (-256652411/625000000) (-109014819/312500000) (imul_py (-1899254333/5000000000) (-1898202059/5000000000) pt40.1 hd9.1 (by norm_num)) (imul_nx (-30792991/1000000000) (30792991/1000000000) pt40.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4688461077/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9118907437/10000000000) := sin_encl2 _ (8853/2048) (iadd (-4688461077/5000000000) (-9118907437/10000000000) (imul_py (-9250477389/10000000000) (-4622676101/5000000000) pt40.2 hd9.1 (by norm_num)) (imul_nx (-25288953/2000000000) (25288953/2000000000) pt40.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-256652411/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-109014819/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4688461077/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9118907437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-171101689/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-271415061/2500000000) := imul_px (-171101689/1250000000) (-271415061/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-3125642209/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1418963519/5000000000) := imul_px (-3125642209/10000000000) (-1418963519/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-943380921/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1215427491/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2822252203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4977700287/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp44 rp45 h1 h2
  have hx10r : (197331542469509527/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15822213466514716467/512000000000000000) := imul_nn (197331542469509527/6400000000000000) (15822213466514716467/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (5977207/1048576) (6050697/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (5873/1024) (36745/1048576) (by norm_num) hx10
  have hc10r : (333951603/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8719064401/10000000000) := cos_encl2 _ (5873/1024) (isub (333951603/400000000) (8719064401/10000000000) (imul_nn (8531306527/10000000000) (8536547949/10000000000) pt43.1 hd10.1 (by norm_num)) (imul_nx (-45629113/2500000000) (45629113/2500000000) pt43.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-5507536407/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-981210003/2000000000) := sin_encl2 _ (5873/1024) (iadd (-5507536407/10000000000) (-981210003/2000000000) (imul_py (-2604196091/5000000000) (-2033279/3906250) pt43.2 hd10.1 (by norm_num)) (imul_px (-11965769/400000000) (11965769/400000000) pt43.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (333951603/400000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8719064401/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-5507536407/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-981210003/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2456819677/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1378605769/5000000000) := imul_nn (2456819677/10000000000) (1378605769/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-217704593/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1443715809/10000000000) := imul_px (-217704593/1250000000) (-1443715809/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (378359689/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3972639029/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (1080615459/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1766992239/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-397263903/2000000000) (-22169513/312500000) hM hS10 (by norm_num)
  have e2 := imul_nn (723505819/500000000) (47429246759/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (2456819677/1000000000) (1378605769/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (7410398727/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (74291937723/10000000000) := iadd (7410398727/2000000000) (74291937723/10000000000) (iadd (2496759373/2000000000) (46719822343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10132945421/5000000000) (26658192469/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1766992239/10000000000) (-989333/19531250) hM hI10 (by norm_num)
  have f3 := icmul (-217704593/125000000) (-1443715809/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (8802396857/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (72499744617/10000000000) := isub (8802396857/2500000000) (72499744617/10000000000) (isub (10386214669/5000000000) (55083377177/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1378605769/10000000000) (-1151634223/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-23374329857/10000000000) (-4833064251/2500000000) hT hi10 (by norm_num)
  have hY := iadd (-12376467813/5000000000) (-20483891227/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (32898350987/10000000000) (37004256023/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (135348357/2000000000) (217704593/2500000000) hM hi10 (by norm_num)
  have hYI := isub (6405506523/2000000000) (18163757119/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1803861398697/10000000000) (-897716064453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2097015381/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-99472549229/2000000000) (-441105298301/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-1460895617/10000000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-249411820881/5000000000) (-441105298301/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1156383001/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (2025073241/78125000) (157083564653/5000000000) hw hi10 (by norm_num)
  have hZI := isub (-157083564653/5000000000) (-128448304423/5000000000) g3 g4 (by norm_num)
  have hPR2 : (21568537783/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (82992528051/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7213885449/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (54345173237/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21568537783/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7213885449/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (13743/1024) (331589/1048576) (21568537783/5000000000) (7213885449/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13743/1024) ≤ t) (h4 : t ≤ (6887/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13743/1024) ≤ t ∧ t ≤ (6887/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp20 rp21 h1 h2
  have hx2r : (4762960851211264701/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2386852316261231879/256000000000000000) := imul_nn (4762960851211264701/512000000000000000) (2386852316261231879/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (395721/131072) (398519/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6205/2048) (1399/131072) (by norm_num) hx2
  have hc2r : (-621841841/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9925085489/10000000000) := cos_encl2 _ (6205/2048) (isub (-621841841/625000000) (-9925085489/10000000000) (imul_py (-1987512101/2000000000) (-248424861/250000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-11908951/10000000000) (11908951/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (504807299/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1221815717/10000000000) := sin_encl2 _ (6205/2048) (iadd (504807299/5000000000) (1221815717/10000000000) (imul_nn (1115683379/10000000000) (139468367/1250000000) pt46.2 hd2.1 (by norm_num)) (imul_nx (-106068781/10000000000) (106068781/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-621841841/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9925085489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (504807299/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1221815717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7035338981/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-343385523/500000000) := imul_px (-7035338981/10000000000) (-343385523/500000000) hp2 hc2 (by norm_num)
  have hi2 : (349303829/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (863954383/10000000000) := imul_nn (349303829/5000000000) (863954383/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2964661019/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (156614477/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (349303829/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (863954383/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp23 rp24 h1 h2
  have hx3r : (7549114341576513627/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7566142832063396113/512000000000000000) := imul_nn (7549114341576513627/512000000000000000) (7566142832063396113/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1141895/524288) (1159545/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4495/2048) (8825/524288) (by norm_num) hx3
  have hc3r : (-186865199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5705658933/10000000000) := cos_encl2 _ (4495/2048) (isub (-186865199/312500000) (-5705658933/10000000000) (imul_py (-5843086529/10000000000) (-1460564693/2500000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-136599839/10000000000) (136599839/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8015812603/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8213668029/10000000000) := sin_encl2 _ (4495/2048) (iadd (8015812603/10000000000) (8213668029/10000000000) (imul_nn (8114165491/10000000000) (8115315141/10000000000) pt47.2 hd3.1 (by norm_num)) (imul_nx (-12294111/1250000000) (12294111/1250000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-186865199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5705658933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8015812603/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8213668029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1726187271/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-636597647/2000000000) := imul_px (-1726187271/5000000000) (-636597647/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2235871221/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (148192651/312500000) := imul_nn (2235871221/5000000000) (148192651/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-487713523/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-10139739/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51703501/100000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1121223843/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp26 rp27 h1 h2
  have hx4r : (9525921702428919897/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (477370463251940593/25600000000000000) := imul_nn (9525921702428919897/512000000000000000) (477370463251940593/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6332291/1048576) (6376573/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12411/2048) (22141/1048576) (by norm_num) hx4
  have hc4r : (1940641089/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (979882731/1000000000) := cos_encl2 _ (12411/2048) (isub (1940641089/2000000000) (979882731/1000000000) (imul_nn (1218741171/1250000000) (9752103387/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-46723923/10000000000) (46723923/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-48374353/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-501596779/2500000000) := sin_encl2 _ (12411/2048) (iadd (-48374353/200000000) (-501596779/2500000000) (imul_py (-2212799031/10000000000) (-442461147/2000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-205918619/10000000000) (205918619/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1940641089/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (979882731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-48374353/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-501596779/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4645909213/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (612426853/1250000000) := imul_nn (4645909213/10000000000) (612426853/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-604679557/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-480330569/5000000000) := imul_px (-604679557/5000000000) (-480330569/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (415819569/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4848716129/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1980495493/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4645458077/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp29 rp30 h1 h2
  have hx5r : (22118505230569014081/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1108419890293977613/51200000000000000) := imul_nn (22118505230569014081/1024000000000000000) (1108419890293977613/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (721035/262144) (733813/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (5683/2048) (6389/262144) (by norm_num) hx5
  have hc5r : (-1177821433/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2311259357/2500000000) := cos_encl2 _ (5683/2048) (isub (-1177821433/1250000000) (-2311259357/2500000000) (imul_py (-9335190721/10000000000) (-9332418171/10000000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-87380743/10000000000) (87380743/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1678347193/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1906397817/5000000000) := sin_encl2 _ (5683/2048) (iadd (1678347193/5000000000) (1906397817/5000000000) (imul_nn (896053149/2500000000) (224079839/625000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-22751821/1000000000) (22751821/1000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1177821433/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2311259357/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1678347193/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1906397817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2106951849/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-786340567/2000000000) := imul_px (-2106951849/5000000000) (-786340567/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (14275253/100000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (852567353/5000000000) := imul_nn (14275253/100000000) (852567353/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-6963501/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (458506647/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2694258143/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6350592783/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp32 rp33 h1 h2
  have hx6r : (24624150385588323903/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2467969492915948843/102400000000000000) := imul_nn (24624150385588323903/1024000000000000000) (2467969492915948843/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5449935/1048576) (5506865/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2675/512) (28465/1048576) (by norm_num) hx6
  have hc6r : (4662709557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5137762143/10000000000) := cos_encl2 _ (2675/512) (isub (4662709557/10000000000) (5137762143/10000000000) (imul_nn (1224833227/2500000000) (612642349/1250000000) pt50.1 hd6.1 (by norm_num)) (imul_nx (-236623351/10000000000) (236623351/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8849632089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8580324403/10000000000) := sin_encl2 _ (2675/512) (iadd (-8849632089/10000000000) (-8580324403/10000000000) (imul_py (-8716584111/10000000000) (-8713372381/10000000000) pt50.2 hd6.1 (by norm_num)) (imul_px (-66523989/5000000000) (66523989/5000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4662709557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5137762143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8849632089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8580324403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (449971873/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2097483301/10000000000) := imul_nn (449971873/2500000000) (2097483301/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3612848359/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1656077693/5000000000) := imul_px (-3612848359/10000000000) (-1656077693/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (436044871/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (602899319/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1775667927/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3038437397/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp35 rp36 h1 h2
  have hx7r : (26742643178454330597/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3350370799137519237/128000000000000000) := imul_nn (26742643178454330597/1024000000000000000) (3350370799137519237/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (515437/524288) (546451/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1037/1024) (15507/524288) (by norm_num) hx7
  have hc7r : (5042554047/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (693331983/1250000000) := cos_encl2 _ (1037/1024) (isub (5042554047/10000000000) (693331983/1250000000) (imul_nn (5293446753/10000000000) (2647881579/5000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-125446353/5000000000) (125446353/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8322278479/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8639257117/10000000000) := sin_encl2 _ (1037/1024) (iadd (8322278479/10000000000) (8639257117/10000000000) (imul_nn (4239456309/5000000000) (4241311489/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-156634139/10000000000) (156634139/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5042554047/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (693331983/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8322278479/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8639257117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1793461329/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2096439653/10000000000) := imul_nn (1793461329/10000000000) (2096439653/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2959945393/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1632666749/5000000000) := imul_nn (2959945393/10000000000) (1632666749/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (3537640813/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (638867031/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (118390333/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1260754179/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp38 rp39 h1 h2
  have hx8r : (28577765107293136443/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14321113897555166849/512000000000000000) := imul_nn (28577765107293136443/1024000000000000000) (14321113897555166849/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1454947/524288) (1488029/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1437/512) (16541/524288) (by norm_num) hx8
  have hc8r : (-1909594277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4667924979/5000000000) := cos_encl2 _ (1437/512) (isub (-1909594277/2000000000) (-4667924979/5000000000) (imul_py (-9444260801/10000000000) (-4719780271/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_px (-12963823/1250000000) (12963823/1250000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2987641371/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3585199919/10000000000) := sin_encl2 _ (1437/512) (iadd (2987641371/10000000000) (3585199919/10000000000) (imul_nn (3285602641/10000000000) (3287238649/10000000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-29796127/1000000000) (29796127/1000000000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1909594277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4667924979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2987641371/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3585199919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1687859511/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-618610261/2000000000) := imul_px (-1687859511/5000000000) (-618610261/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (123729067/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (12675601/100000000) := imul_nn (123729067/1250000000) (12675601/100000000) hp8 hs8 (by norm_num)
  have hS8 : (161921791/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2017884943/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (178920183/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1514266199/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp41 rp42 h1 h2
  have hx9r : (7549114341579702003/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15132285664120683457/512000000000000000) := imul_nn (7549114341579702003/256000000000000000) (15132285664120683457/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2283699/524288) (2318669/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8989/2048) (17485/524288) (by norm_num) hx9
  have hc9r : (-698505569/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22866419/80000000) := cos_encl2 _ (8989/2048) (isub (-698505569/2000000000) (-22866419/80000000) (imul_py (-1588149149/5000000000) (-1587265961/5000000000) pt53.1 hd9.1 (by norm_num)) (imul_nx (-316229547/10000000000) (316229547/10000000000) pt53.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4794038719/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-937094527/1000000000) := sin_encl2 _ (8989/2048) (iadd (-4794038719/5000000000) (-937094527/1000000000) (imul_py (-4741073959/5000000000) (-947687479/1000000000) pt53.2 hd9.1 (by norm_num)) (imul_nx (-1324119/125000000) (1324119/125000000) pt53.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-698505569/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-22866419/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4794038719/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-937094527/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-145522063/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-889542267/10000000000) := imul_px (-145522063/1250000000) (-889542267/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3196027337/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2916364613/10000000000) := imul_px (-3196027337/10000000000) (-2916364613/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-1002254713/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (282085669/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2529418519/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2327483191/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp44 rp45 h1 h2
  have hx10r : (3164442693300431073/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (7928951767728069003/256000000000000000) := imul_nn (3164442693300431073/102400000000000000) (7928951767728069003/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6049909/1048576) (6123403/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (743/128) (36747/1048576) (by norm_num) hx10
  have hc10r : (2177515799/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (903823789/1000000000) := cos_encl2 _ (743/128) (isub (2177515799/2500000000) (903823789/1000000000) (imul_nn (1774285011/2000000000) (8876876031/10000000000) pt54.1 hd10.1 (by norm_num)) (imul_nx (-161361859/10000000000) (161361859/10000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-491554937/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2145273773/5000000000) := sin_encl2 _ (743/128) (iadd (-491554937/1000000000) (-2145273773/5000000000) (imul_py (-4604462177/10000000000) (-4601634739/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-311087193/10000000000) (311087193/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2177515799/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (903823789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-491554937/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2145273773/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2563132437/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (571628621/2000000000) := imul_nn (2563132437/10000000000) (571628621/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1554433919/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-315647583/2500000000) := imul_px (-1554433919/10000000000) (-315647583/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (390219431/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3986485781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (4874923/50000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (67847521/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1993242891/10000000000) (-731661433/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (6542584647/5000000000) (22815716657/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (2563132437/1000000000) (571628621/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (36723250773/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (73481202931/10000000000) := iadd (36723250773/10000000000) (73481202931/10000000000) (iadd (11091926403/10000000000) (44899771881/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20948381407/10000000000) (26811452709/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-67847521/400000000) (-457024031/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-1554433919/1000000000) (-315647583/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (17015654379/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (70863432633/10000000000) := isub (17015654379/5000000000) (70863432633/10000000000) (isub (10702702719/5000000000) (55319093443/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1429071553/10000000000) (-1201468329/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-20908957813/10000000000) (-16945096613/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-11169014683/5000000000) (-9073282471/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (17199770059/5000000000) (38445374149/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (295919609/5000000000) (2428803/31250000) hM hi10 (by norm_num)
  have hYI := isub (16811161579/5000000000) (37853534931/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-452999124527/2500000000) (-225443612337/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4203491211/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-64736816217/1250000000) (-115568367099/2500000000) hw hr10 (by norm_num)
  have g2 := imul_px (-163351233/1250000000) (0) hwi hi10 (by norm_num)
  have hZ := iadd (-1298003349/25000000) (-115568367099/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (480567177/2000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (113857170139/5000000000) (281662881777/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-281662881777/10000000000) (-225311504393/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20734927707/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (80797938711/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1275735061/1000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (10434935037/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20734927707/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1275735061/1000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (1/2) (17/32) (6887/512) (331589/1048576) (20734927707/5000000000) (1275735061/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (857/64) ≤ t) (h4 : t ≤ (13743/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (857/64) ≤ t ∧ t ≤ (13743/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (297013566869537499/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4762960851223770831/512000000000000000) := imul_nn (297013566869537499/32000000000000000) (4762960851223770831/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (785935/262144) (791537/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3081/1024) (2801/262144) (by norm_num) hx2
  have hc2r : (-2481523477/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4948615699/5000000000) := cos_encl2 _ (3081/1024) (isub (-2481523477/2500000000) (-4948615699/5000000000) (imul_py (-4955972781/5000000000) (-309730617/312500000) pt19.1 hd2.1 (by norm_num)) (imul_px (-7074173/5000000000) (7074173/5000000000) pt19.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (243630247/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (44688889/312500000) := sin_encl2 _ (3081/1024) (iadd (243630247/2000000000) (44688889/312500000) (imul_nn (1324060047/10000000000) (331033909/2500000000) pt19.2 hd2.1 (by norm_num)) (imul_nx (-26477203/2500000000) (26477203/2500000000) pt19.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2481523477/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4948615699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (243630247/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (44688889/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4292757/6250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-335084427/500000000) := imul_px (-4292757/6250000) (-335084427/500000000) hp2 hc2 (by norm_num)
  have hi2 : (824843821/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (197905307/2000000000) := imul_nn (824843821/10000000000) (197905307/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1957243/6250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (164915573/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (824843821/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (197905307/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (470755365693885773/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15098228683178053257/1024000000000000000) := imul_nn (470755365693885773/32000000000000000) (15098228683178053257/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2248429/1048576) (2283795/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2213/1024) (17683/1048576) (by norm_num) hx3
  have hc3r : (-2853251349/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1356379403/2500000000) := cos_encl2 _ (2213/1024) (isub (-2853251349/5000000000) (-1356379403/2500000000) (imul_py (-5566405911/10000000000) (-5565614399/10000000000) pt22.1 hd3.1 (by norm_num)) (imul_px (-140096787/10000000000) (140096787/10000000000) pt22.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8212482077/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (840140513/1000000000) := sin_encl2 _ (2213/1024) (iadd (8212482077/10000000000) (840140513/1000000000) (imul_nn (8306352961/10000000000) (4153767123/5000000000) pt22.2 hd3.1 (by norm_num)) (imul_nx (-23467721/2500000000) (23467721/2500000000) pt22.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2853251349/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1356379403/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8212482077/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (840140513/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-795865161/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1462279441/5000000000) := imul_px (-795865161/2500000000) (-1462279441/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (553354747/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4686853577/10000000000) := imul_nn (553354747/1250000000) (4686853577/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-12967961/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (186876289/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5251681797/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (354773757/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (594027133739473503/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (952592170244143977/51200000000000000) := imul_nn (594027133739473503/32000000000000000) (952592170244143977/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6288285/1048576) (6332515/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12325/2048) (22115/1048576) (by norm_num) hx4
  have hc4r : (959320499/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2426468931/2500000000) := cos_encl2 _ (12325/2048) (isub (959320499/1000000000) (2426468931/2500000000) (imul_nn (1929693437/2000000000) (9650613529/10000000000) pt25.1 hd4.1 (by norm_num)) (imul_nx (-11052439/2000000000) (11052439/2000000000) pt25.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-564755301/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1208060537/5000000000) := sin_encl2 _ (12325/2048) (iadd (-564755301/2000000000) (-1208060537/5000000000) (imul_py (-2620240167/10000000000) (-654914353/2500000000) pt25.2 hd4.1 (by norm_num)) (imul_px (-101768169/5000000000) (101768169/5000000000) pt25.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (959320499/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2426468931/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-564755301/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1208060537/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4398502479/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4647190641/10000000000) := imul_nn (4398502479/10000000000) (4647190641/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1352029237/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1107796043/10000000000) := imul_px (-1352029237/10000000000) (-1107796043/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (869326127/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5020943219/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (48745657/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4568584069/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (1379288290955224119/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2211850523059406757/102400000000000000) := imul_nn (1379288290955224119/64000000000000000) (2211850523059406757/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1416415/524288) (1442081/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (5583/2048) (12833/524288) (by norm_num) hx5
  have hc5r : (-9247876631/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2261881513/2500000000) := cos_encl2 _ (5583/2048) (isub (-9247876631/10000000000) (-2261881513/2500000000) (imul_py (-9149071699/10000000000) (-1143291373/1250000000) pt28.1 hd5.1 (by norm_num)) (imul_px (-24701233/2500000000) (24701233/2500000000) pt28.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476436493/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2130292459/5000000000) := sin_encl2 _ (5583/2048) (iadd (476436493/1250000000) (2130292459/5000000000) (imul_nn (2017716909/5000000000) (1009160761/2500000000) pt28.2 hd5.1 (by norm_num)) (imul_nx (-111970937/5000000000) (111970937/5000000000) pt28.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9247876631/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2261881513/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476436493/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2130292459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-49161413/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3658971529/10000000000) := imul_px (-49161413/125000000) (-3658971529/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1541431373/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (56622829/312500000) := imul_nn (1541431373/10000000000) (56622829/312500000) hp5 hs5 (by norm_num)
  have hS5 : (82743519/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (136197169/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5441083933/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6380514597/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (1535537865127642697/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4924830077122678227/204800000000000000) := imul_nn (1535537865127642697/64000000000000000) (4924830077122678227/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2696529/524288) (2725039/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10589/2048) (14255/524288) (by norm_num) hx6
  have hc6r : (4176238311/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4665609463/10000000000) := cos_encl2 _ (10589/2048) (isub (4176238311/10000000000) (4665609463/10000000000) (imul_nn (4420106687/10000000000) (4421741087/10000000000) pt31.1 hd6.1 (by norm_num)) (imul_nx (-30483547/1250000000) (30483547/1250000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-142023691/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8845753233/10000000000) := sin_encl2 _ (10589/2048) (iadd (-142023691/156250000) (-8845753233/10000000000) (imul_py (-8969292379/10000000000) (-4482988539/5000000000) pt31.2 hd6.1 (by norm_num)) (imul_px (-24044769/2000000000) (24044769/2000000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4176238311/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4665609463/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-142023691/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8845753233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (152431607/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (900504149/5000000000) := imul_nn (152431607/1000000000) (900504149/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3508715051/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-645735363/2000000000) := imul_px (-3508715051/10000000000) (-645735363/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (387606733/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (790744997/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (966184441/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1575918891/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7r : (1667644997739602803/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6685660794619852893/256000000000000000) := imul_nn (1667644997739602803/64000000000000000) (6685660794619852893/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (968989/1048576) (1030883/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1953/2048) (30947/1048576) (by norm_num) hx7
  have hc7r : (2772098247/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (94188859/156250000) := cos_encl2 _ (1953/2048) (isub (2772098247/5000000000) (94188859/156250000) (imul_nn (90388773/156250000) (2893700999/5000000000) pt34.1 hd7.1 (by norm_num)) (imul_px (-120342489/5000000000) (120342489/5000000000) pt34.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (7980762363/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (520370339/625000000) := sin_encl2 _ (1953/2048) (iadd (7980762363/10000000000) (520370339/625000000) (imul_nn (8151568037/10000000000) (32620479/40000000) pt34.2 hd7.1 (by norm_num)) (imul_px (-85402837/5000000000) (85402837/5000000000) pt34.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2772098247/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (94188859/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (7980762363/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (520370339/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (927771021/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1071991479/5000000000) := imul_nn (927771021/5000000000) (1071991479/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (133550823/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2961244967/10000000000) := imul_nn (133550823/500000000) (2961244967/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3793575707/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2653481473/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2301692671/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6113082749/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (1782081401218818157/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28577765107318231161/1024000000000000000) := imul_nn (1782081401218818157/64000000000000000) (28577765107318231161/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (88869/32768) (90939/32768) hx8r (by norm_num)
  have hd8 := dtrig _ (5619/2048) (1035/32768) (by norm_num) hx8
  have hc8r : (-467050611/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1818322339/2000000000) := cos_encl2 _ (5619/2048) (isub (-467050611/500000000) (-1818322339/2000000000) (imul_py (-9218611209/10000000000) (-4607006353/5000000000) pt37.1 hd8.1 (by norm_num)) (imul_px (-122401011/10000000000) (122401011/10000000000) pt37.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (716418977/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4166380401/10000000000) := sin_encl2 _ (5619/2048) (iadd (716418977/2000000000) (4166380401/10000000000) (imul_nn (484158889/1250000000) (1937602087/5000000000) pt37.2 hd8.1 (by norm_num)) (imul_nx (-291176227/10000000000) (291176227/10000000000) pt37.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-467050611/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1818322339/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (716418977/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (4166380401/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1547382197/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-564524213/2000000000) := imul_px (-1547382197/5000000000) (-564524213/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (1112112661/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (345090163/2500000000) := imul_nn (1112112661/10000000000) (345090163/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (698811313/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2484341881/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5715498003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (7493443401/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (470755365694084597/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30196457366343916473/1024000000000000000) := imul_nn (470755365694084597/16000000000000000) (30196457366343916473/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4497831/1048576) (4567641/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (8853/2048) (34905/1048576) (by norm_num) hx9
  have hc9r : (-256652411/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-109014819/312500000) := cos_encl2 _ (8853/2048) (isub (-256652411/625000000) (-109014819/312500000) (imul_py (-1899254333/5000000000) (-1898202059/5000000000) pt40.1 hd9.1 (by norm_num)) (imul_nx (-30792991/1000000000) (30792991/1000000000) pt40.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4688461077/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9118907437/10000000000) := sin_encl2 _ (8853/2048) (iadd (-4688461077/5000000000) (-9118907437/10000000000) (imul_py (-9250477389/10000000000) (-4622676101/5000000000) pt40.2 hd9.1 (by norm_num)) (imul_nx (-25288953/2000000000) (25288953/2000000000) pt40.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-256652411/625000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-109014819/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4688461077/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9118907437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1277980319/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-63351057/625000000) := imul_px (-1277980319/10000000000) (-63351057/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-583645499/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-662401257/2500000000) := imul_px (-583645499/2000000000) (-662401257/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-289584503/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1470724969/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (699317627/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4843838373/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-68940233/1000000000) (8483921/312500000) hM hS9 (by norm_num)
  have e2 := imul_nn (9364300099/2500000000) (16252165713/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-11501822871/10000000000) (-570159513/625000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (5053195039/2000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (14039399029/2500000000) := iadd (5053195039/2000000000) (14039399029/2500000000) (iadd (18383899033/5000000000) (16320037081/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-971621051/1250000000) (19738450439/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1135274619/5000000000) (-1223805847/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-5252809491/2000000000) (-5961611313/2500000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (17297282691/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (12068261783/2500000000) := isub (17297282691/10000000000) (12068261783/2500000000) (isub (-6549162561/10000000000) (22008999677/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (443457399/10000000000) (23962131/400000000) hM hr9 (by norm_num)
  have u2 := imul_px (-9791308707/2500000000) (-554372927/156250000) hT hi9 (by norm_num)
  have hY := iadd (-38721777429/10000000000) (-34880814053/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-17151644067/10000000000) (-6786481981/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (1159202199/10000000000) (1367919139/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-9259781603/5000000000) (-14732166161/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1803841867447/10000000000) (-224426574707/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (857/1024) (16776123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (1819860573/100000000) (230527440519/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-2447827177/5000000000) (-554372927/2500000000) hwi hi9 (by norm_num)
  have hZ := iadd (88545201473/5000000000) (228309948811/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2143955509/10000000000) (-848310247/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (14866044519/312500000) (263201046711/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-528546048931/10000000000) (-95312346971/2000000000) g3 g4 (by norm_num)
  have hPR2 : (22173054087/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (77632465839/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19769420873/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (53120220079/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22173054087/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19769420873/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (17/32) (9/16) (13743/1024) (5221301/16777216) (22173054087/5000000000) (19769420873/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13743/1024) ≤ t) (h4 : t ≤ (6887/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13743/1024) ≤ t ∧ t ≤ (6887/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (4762960851211264701/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2386852316261231879/256000000000000000) := imul_nn (4762960851211264701/512000000000000000) (2386852316261231879/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (395721/131072) (398519/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6205/2048) (1399/131072) (by norm_num) hx2
  have hc2r : (-621841841/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9925085489/10000000000) := cos_encl2 _ (6205/2048) (isub (-621841841/625000000) (-9925085489/10000000000) (imul_py (-1987512101/2000000000) (-248424861/250000000) pt46.1 hd2.1 (by norm_num)) (imul_px (-11908951/10000000000) (11908951/10000000000) pt46.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (504807299/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1221815717/10000000000) := sin_encl2 _ (6205/2048) (iadd (504807299/5000000000) (1221815717/10000000000) (imul_nn (1115683379/10000000000) (139468367/1250000000) pt46.2 hd2.1 (by norm_num)) (imul_nx (-106068781/10000000000) (106068781/10000000000) pt46.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-621841841/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9925085489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (504807299/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1221815717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6884586029/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3360274657/5000000000) := imul_px (-6884586029/10000000000) (-3360274657/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (683637909/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (211360401/2500000000) := imul_nn (683637909/10000000000) (211360401/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3115413971/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1639725343/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (683637909/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (211360401/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp57 rp58 h1 h2
  have hx3r : (7549114341576513627/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7566142832063396113/512000000000000000) := imul_nn (7549114341576513627/512000000000000000) (7566142832063396113/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1141895/524288) (1159545/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4495/2048) (8825/524288) (by norm_num) hx3
  have hc3r : (-186865199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5705658933/10000000000) := cos_encl2 _ (4495/2048) (isub (-186865199/312500000) (-5705658933/10000000000) (imul_py (-5843086529/10000000000) (-1460564693/2500000000) pt47.1 hd3.1 (by norm_num)) (imul_px (-136599839/10000000000) (136599839/10000000000) pt47.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8015812603/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8213668029/10000000000) := sin_encl2 _ (4495/2048) (iadd (8015812603/10000000000) (8213668029/10000000000) (imul_nn (8114165491/10000000000) (8115315141/10000000000) pt47.2 hd3.1 (by norm_num)) (imul_nx (-12294111/1250000000) (12294111/1250000000) pt47.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-186865199/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5705658933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8015812603/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8213668029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-833965093/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3075565633/10000000000) := imul_px (-833965093/2500000000) (-3075565633/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2160412851/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (71595649/156250000) := imul_nn (2160412851/5000000000) (71595649/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-220446401/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (203885053/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5004463611/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (271378157/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (9525921702428919897/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (477370463251940593/25600000000000000) := imul_nn (9525921702428919897/512000000000000000) (477370463251940593/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6332291/1048576) (6376573/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12411/2048) (22141/1048576) (by norm_num) hx4
  have hc4r : (1940641089/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (979882731/1000000000) := cos_encl2 _ (12411/2048) (isub (1940641089/2000000000) (979882731/1000000000) (imul_nn (1218741171/1250000000) (9752103387/10000000000) pt48.1 hd4.1 (by norm_num)) (imul_nx (-46723923/10000000000) (46723923/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-48374353/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-501596779/2500000000) := sin_encl2 _ (12411/2048) (iadd (-48374353/200000000) (-501596779/2500000000) (imul_py (-2212799031/10000000000) (-442461147/2000000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-205918619/10000000000) (205918619/10000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1940641089/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (979882731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-48374353/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-501596779/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4448937893/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2345848013/5000000000) := imul_nn (4448937893/10000000000) (2345848013/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1158086333/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-183986451/2000000000) := imul_px (-1158086333/10000000000) (-183986451/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1057122873/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4895581079/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1923188639/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (901526177/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp61 rp62 h1 h2
  have hx5r : (22118505230569014081/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1108419890293977613/51200000000000000) := imul_nn (22118505230569014081/1024000000000000000) (1108419890293977613/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (721035/262144) (733813/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (5683/2048) (6389/262144) (by norm_num) hx5
  have hc5r : (-1177821433/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2311259357/2500000000) := cos_encl2 _ (5683/2048) (isub (-1177821433/1250000000) (-2311259357/2500000000) (imul_py (-9335190721/10000000000) (-9332418171/10000000000) pt49.1 hd5.1 (by norm_num)) (imul_px (-87380743/10000000000) (87380743/10000000000) pt49.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1678347193/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1906397817/5000000000) := sin_encl2 _ (5683/2048) (iadd (1678347193/5000000000) (1906397817/5000000000) (imul_nn (896053149/2500000000) (224079839/625000000) pt49.2 hd5.1 (by norm_num)) (imul_nx (-22751821/1000000000) (22751821/1000000000) pt49.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1177821433/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2311259357/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1678347193/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1906397817/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4007206807/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-58419507/156250000) := imul_px (-4007206807/10000000000) (-58419507/156250000) hp5 hc5 (by norm_num)
  have hi5 : (3393759/25000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (81074793/500000000) := imul_nn (3393759/25000000) (81074793/500000000) hp5 hs5 (by norm_num)
  have hS5 : (44256937/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1156732631/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2601940439/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1225825349/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (24624150385588323903/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2467969492915948843/102400000000000000) := imul_nn (24624150385588323903/1024000000000000000) (2467969492915948843/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5449935/1048576) (5506865/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (2675/512) (28465/1048576) (by norm_num) hx6
  have hc6r : (4662709557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5137762143/10000000000) := cos_encl2 _ (2675/512) (isub (4662709557/10000000000) (5137762143/10000000000) (imul_nn (1224833227/2500000000) (612642349/1250000000) pt50.1 hd6.1 (by norm_num)) (imul_nx (-236623351/10000000000) (236623351/10000000000) pt50.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8849632089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8580324403/10000000000) := sin_encl2 _ (2675/512) (iadd (-8849632089/10000000000) (-8580324403/10000000000) (imul_py (-8716584111/10000000000) (-8713372381/10000000000) pt50.2 hd6.1 (by norm_num)) (imul_px (-66523989/5000000000) (66523989/5000000000) pt50.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4662709557/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (5137762143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8849632089/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8580324403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (425469201/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1983267637/10000000000) := imul_nn (425469201/2500000000) (1983267637/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-683223101/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1565897993/5000000000) := imul_px (-683223101/2000000000) (-1565897993/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1923161489/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (785000067/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1787765373/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2997330759/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp65 rp66 h1 h2
  have hx7r : (26742643178454330597/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3350370799137519237/128000000000000000) := imul_nn (26742643178454330597/1024000000000000000) (3350370799137519237/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (515437/524288) (546451/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1037/1024) (15507/524288) (by norm_num) hx7
  have hc7r : (5042554047/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (693331983/1250000000) := cos_encl2 _ (1037/1024) (isub (5042554047/10000000000) (693331983/1250000000) (imul_nn (5293446753/10000000000) (2647881579/5000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-125446353/5000000000) (125446353/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (8322278479/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (8639257117/10000000000) := sin_encl2 _ (1037/1024) (iadd (8322278479/10000000000) (8639257117/10000000000) (imul_nn (4239456309/5000000000) (4241311489/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-156634139/10000000000) (156634139/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (5042554047/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (693331983/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (8322278479/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (8639257117/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (168765141/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (197275449/1000000000) := imul_nn (168765141/1000000000) (197275449/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2785315711/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (153634313/500000000) := imul_nn (2785315711/10000000000) (153634313/500000000) hp7 hs7 (by norm_num)
  have hS7 : (3610812899/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2556377379/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1143270271/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6070017019/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (28577765107293136443/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14321113897555166849/512000000000000000) := imul_nn (28577765107293136443/1024000000000000000) (14321113897555166849/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1454947/524288) (1488029/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1437/512) (16541/524288) (by norm_num) hx8
  have hc8r : (-1909594277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4667924979/5000000000) := cos_encl2 _ (1437/512) (isub (-1909594277/2000000000) (-4667924979/5000000000) (imul_py (-9444260801/10000000000) (-4719780271/5000000000) pt52.1 hd8.1 (by norm_num)) (imul_px (-12963823/1250000000) (12963823/1250000000) pt52.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2987641371/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3585199919/10000000000) := sin_encl2 _ (1437/512) (iadd (2987641371/10000000000) (3585199919/10000000000) (imul_nn (3285602641/10000000000) (3287238649/10000000000) pt52.2 hd8.1 (by norm_num)) (imul_nx (-29796127/1000000000) (29796127/1000000000) pt52.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1909594277/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4667924979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2987641371/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (3585199919/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1581665947/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-724612083/2500000000) := imul_px (-1581665947/5000000000) (-724612083/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (463778027/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (1187810143/10000000000) := imul_nn (463778027/5000000000) (1187810143/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (89496201/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1107153213/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2750318569/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3628913581/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp69 rp70 h1 h2
  have hx9r : (7549114341579702003/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15132285664120683457/512000000000000000) := imul_nn (7549114341579702003/256000000000000000) (15132285664120683457/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2283699/524288) (2318669/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (8989/2048) (17485/524288) (by norm_num) hx9
  have hc9r : (-698505569/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22866419/80000000) := cos_encl2 _ (8989/2048) (isub (-698505569/2000000000) (-22866419/80000000) (imul_py (-1588149149/5000000000) (-1587265961/5000000000) pt53.1 hd9.1 (by norm_num)) (imul_nx (-316229547/10000000000) (316229547/10000000000) pt53.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4794038719/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-937094527/1000000000) := sin_encl2 _ (8989/2048) (iadd (-4794038719/5000000000) (-937094527/1000000000) (imul_py (-4741073959/5000000000) (-947687479/1000000000) pt53.2 hd9.1 (by norm_num)) (imul_nx (-1324119/125000000) (1324119/125000000) pt53.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-698505569/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-22866419/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4794038719/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-937094527/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-1086922833/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-103814141/1250000000) := imul_px (-1086922833/10000000000) (-103814141/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-745985483/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2722837563/10000000000) := imul_px (-745985483/2500000000) (-2722837563/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-159860457/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (691896649/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1258347603/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4534989599/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-648653109/10000000000) (299738357/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (33776310757/10000000000) (15250231137/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-9782305497/10000000000) (-934327269/1250000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (23345352151/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (53826044753/10000000000) := iadd (23345352151/10000000000) (53826044753/10000000000) (iadd (2070478603/625000000) (12260132581/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8601241933/10000000000) (18613641491/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-17006211/80000000) (-137631769/1250000000) hM hI9 (by norm_num)
  have f3 := icmul (-6713869347/2500000000) (-24505538067/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (8502675143/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (23797447627/5000000000) := isub (8502675143/5000000000) (23797447627/5000000000) (isub (-7500187781/10000000000) (10369708933/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (363349493/10000000000) (254747539/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-40137515793/10000000000) (-18271463197/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-397741663/100000000) (-9008357829/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7310192921/5000000000) (-11146232341/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (1191241433/10000000000) (1398722781/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-16019108623/10000000000) (-6168736887/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-905988483429/5000000000) (-901764683723/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8388061523/10000000000) (4203491211/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (149785481639/10000000000) (39389582763/2000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-200687579/400000000) (-2283932899/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (36192073041/2500000000) (48665995229/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1827548231/10000000000) (-696639521/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (98214350153/2000000000) (540683405123/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-271255476677/5000000000) (-245884195143/5000000000) g3 g4 (by norm_num)
  have hPR2 : (21351257479/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (75515572171/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4537709401/2500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (10210207709/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21351257479/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4537709401/2500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (17/32) (9/16) (6887/512) (5221301/16777216) (21351257479/5000000000) (4537709401/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_G4x_c12
end EM

#print axioms EM.RB2_G4x_c12.tile0
#print axioms EM.RB2_G4x_c12.tile1
#print axioms EM.RB2_G4x_c12.tile2
#print axioms EM.RB2_G4x_c12.tile3
#print axioms EM.RB2_G4x_c12.tile4
#print axioms EM.RB2_G4x_c12.tile5
