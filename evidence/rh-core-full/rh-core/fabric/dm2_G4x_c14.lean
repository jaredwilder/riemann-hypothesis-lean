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
namespace RB2_G4x_c14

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

theorem pt0 : ((-4979397387/5000000000) ≤ Real.cos (781/256) ∧ Real.cos (781/256) ≤ (-9958794773/10000000000)) ∧ ((906866391/10000000000) ≤ Real.sin (781/256) ∧ Real.sin (781/256) ≤ (113358299/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-6109270293/10000000000) ≤ Real.cos (4563/2048) ∧ Real.cos (4563/2048) ≤ (-1527317573/2500000000)) ∧ ((7916869109/10000000000) ≤ Real.sin (4563/2048) ∧ Real.sin (4563/2048) ≤ (791686911/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9836399459/10000000000) ≤ Real.cos (12497/2048) ∧ Real.cos (12497/2048) ≤ (491819973/500000000)) ∧ ((-900728271/5000000000) ≤ Real.sin (12497/2048) ∧ Real.sin (12497/2048) ≤ (-1801456541/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9499057337/10000000000) ≤ Real.cos (5783/2048) ∧ Real.cos (5783/2048) ≤ (-1187382167/1250000000)) ∧ ((1562682767/5000000000) ≤ Real.sin (5783/2048) ∧ Real.sin (5783/2048) ≤ (625073107/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((4789930641/10000000000) ≤ Real.cos (1097/1024) ∧ Real.cos (1097/1024) ≤ (2394965321/5000000000)) ∧ ((4389093427/5000000000) ≤ Real.sin (1097/1024) ∧ Real.sin (1097/1024) ≤ (1755637371/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9632452453/10000000000) ≤ Real.cos (5877/2048) ∧ Real.cos (5877/2048) ≤ (-2408113113/2500000000)) ∧ ((2686235237/10000000000) ≤ Real.sin (5877/2048) ∧ Real.sin (5877/2048) ≤ (1343117619/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-2540086269/10000000000) ≤ Real.cos (9125/2048) ∧ Real.cos (9125/2048) ≤ (-635021567/2500000000)) ∧ ((-9672019529/10000000000) ≤ Real.sin (9125/2048) ∧ Real.sin (9125/2048) ≤ (-1209002441/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-997563901/1000000000) ≤ Real.cos (6291/2048) ∧ Real.cos (6291/2048) ≤ (-9975639009/10000000000)) ∧ ((348793041/5000000000) ≤ Real.sin (6291/2048) ∧ Real.sin (6291/2048) ≤ (697586083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt25 : ((-254748781/400000000) ≤ Real.cos (4631/2048) ∧ Real.cos (4631/2048) ≤ (-1592179881/2500000000)) ∧ ((1927423987/2500000000) ≤ Real.sin (4631/2048) ∧ Real.sin (4631/2048) ≤ (7709695949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt26 : ((9903353127/10000000000) ≤ Real.cos (12583/2048) ∧ Real.cos (12583/2048) ≤ (1237919141/1250000000)) ∧ ((-1386937933/10000000000) ≤ Real.sin (12583/2048) ∧ Real.sin (12583/2048) ≤ (-346734483/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt27 : ((-4820140467/5000000000) ≤ Real.cos (5883/2048) ∧ Real.cos (5883/2048) ≤ (-9640280933/10000000000)) ∧ ((2658003673/10000000000) ≤ Real.sin (5883/2048) ∧ Real.sin (5883/2048) ≤ (1329001837/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((5815387033/10000000000) ≤ Real.cos (5461/1024) ∧ Real.cos (5461/1024) ≤ (2907693517/5000000000)) ∧ ((-8135187377/10000000000) ≤ Real.sin (5461/1024) ∧ Real.sin (5461/1024) ≤ (-508449211/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((133226299/312500000) ≤ Real.cos (2315/2048) ∧ Real.cos (2315/2048) ≤ (4263241569/10000000000)) ∧ ((4522852289/5000000000) ≤ Real.sin (2315/2048) ∧ Real.sin (2315/2048) ≤ (9045704579/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-9782439757/10000000000) ≤ Real.cos (3003/1024) ∧ Real.cos (3003/1024) ≤ (-2445609939/2500000000)) ∧ ((2074577647/10000000000) ≤ Real.sin (3003/1024) ∧ Real.sin (3003/1024) ≤ (129661103/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-1887882323/10000000000) ≤ Real.cos (4631/1024) ∧ Real.cos (4631/1024) ≤ (-943941161/5000000000)) ∧ ((-613761139/625000000) ≤ Real.sin (4631/1024) ∧ Real.sin (4631/1024) ≤ (-9820178223/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((9431377617/10000000000) ≤ Real.cos (6087/1024) ∧ Real.cos (6087/1024) ≤ (4715688809/5000000000)) ∧ ((-415502637/1250000000) ≤ Real.sin (6087/1024) ∧ Real.sin (6087/1024) ≤ (-664804219/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp33 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt35 : ((-4983980863/5000000000) ≤ Real.cos (3135/1024) ∧ Real.cos (3135/1024) ≤ (-398718469/400000000)) ∧ ((199959221/2500000000) ≤ Real.sin (3135/1024) ∧ Real.sin (3135/1024) ≤ (159967377/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp36 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt38 : ((-3119927389/5000000000) ≤ Real.cos (4597/2048) ∧ Real.cos (4597/2048) ≤ (-6239854777/10000000000)) ∧ ((7814359369/10000000000) ≤ Real.sin (4597/2048) ∧ Real.sin (4597/2048) ≤ (781435937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp39 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt41 : ((9872052191/10000000000) ≤ Real.cos (3135/512) ∧ Real.cos (3135/512) ≤ (308501631/312500000)) ∧ ((-398637173/2500000000) ≤ Real.sin (3135/512) ∧ Real.sin (3135/512) ≤ (-1594548691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp42 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt44 : ((-9572521827/10000000000) ≤ Real.cos (5833/2048) ∧ Real.cos (5833/2048) ≤ (-4786260913/5000000000)) ∧ ((2892546607/10000000000) ≤ Real.sin (5833/2048) ∧ Real.sin (5833/2048) ≤ (180784163/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp45 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt47 : ((2797421037/5000000000) ≤ Real.cos (10867/2048) ∧ Real.cos (10867/2048) ≤ (223793683/400000000)) ∧ ((-8288410111/10000000000) ≤ Real.sin (10867/2048) ∧ Real.sin (10867/2048) ≤ (-828841011/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp48 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((2263192541/5000000000) ≤ Real.cos (2255/2048) ∧ Real.cos (2255/2048) ≤ (4526385083/10000000000)) ∧ ((557308817/625000000) ≤ Real.sin (2255/2048) ∧ Real.sin (2255/2048) ≤ (8916941073/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-9712843563/10000000000) ≤ Real.cos (2971/1024) ∧ Real.cos (2971/1024) ≤ (-4856421781/5000000000)) ∧ ((2379216241/10000000000) ≤ Real.sin (2971/1024) ∧ Real.sin (2971/1024) ≤ (1189608121/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-2212842471/10000000000) ≤ Real.cos (4597/1024) ∧ Real.cos (4597/1024) ≤ (-221284247/1000000000)) ∧ ((-975209353/1000000000) ≤ Real.sin (4597/1024) ∧ Real.sin (4597/1024) ≤ (-9752093529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((9310496571/10000000000) ≤ Real.cos (12103/2048) ∧ Real.cos (12103/2048) ≤ (2327624143/2500000000)) ∧ ((-57014453/156250000) ≤ Real.sin (12103/2048) ∧ Real.sin (12103/2048) ≤ (-3648924991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((6128509961/10000000000) ≤ Real.cos (933/1024) ∧ Real.cos (933/1024) ≤ (3064254981/5000000000)) ∧ ((3950992459/5000000000) ≤ Real.sin (933/1024) ∧ Real.sin (933/1024) ≤ (7901984919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-490957113/1000000000) ≤ Real.cos (1067/512) ∧ Real.cos (1067/512) ≤ (-4909571129/10000000000)) ∧ ((348473497/400000000) ≤ Real.sin (1067/512) ∧ Real.sin (1067/512) ≤ (4355918713/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-9997690283/10000000000) ≤ Real.cos (3239/1024) ∧ Real.cos (3239/1024) ≤ (-4998845141/5000000000)) ∧ ((-53729073/2500000000) ≤ Real.sin (3239/1024) ∧ Real.sin (3239/1024) ≤ (-214916291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-2497021447/2500000000) ≤ Real.cos (3167/1024) ∧ Real.cos (3167/1024) ≤ (-9988085787/10000000000)) ∧ ((60999783/1250000000) ≤ Real.sin (3167/1024) ∧ Real.sin (3167/1024) ≤ (97599653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 17 32 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 16 32 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-103455441/156250000) ≤ Real.cos (4699/2048) ∧ Real.cos (4699/2048) ≤ (-6621148223/10000000000)) ∧ ((234188251/312500000) ≤ Real.sin (4699/2048) ∧ Real.sin (4699/2048) ≤ (7494024033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 17 32 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 16 32 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((1990569269/2000000000) ≤ Real.cos (12669/2048) ∧ Real.cos (12669/2048) ≤ (4976423173/5000000000)) ∧ ((-484987017/5000000000) ≤ Real.sin (12669/2048) ∧ Real.sin (12669/2048) ≤ (-969974033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 17 32 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 16 32 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-9757457157/10000000000) ≤ Real.cos (2991/1024) ∧ Real.cos (2991/1024) ≤ (-2439364289/2500000000)) ∧ ((2189070541/10000000000) ≤ Real.sin (2991/1024) ∧ Real.sin (2991/1024) ≤ (1094535271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 17 32 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 16 32 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((3123776287/5000000000) ≤ Real.cos (11033/2048) ∧ Real.cos (11033/2048) ≤ (249902103/400000000)) ∧ ((-3904103189/5000000000) ≤ Real.sin (11033/2048) ∧ Real.sin (11033/2048) ≤ (-7808206377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 17 32 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 16 32 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((232604699/625000000) ≤ Real.cos (609/512) ∧ Real.cos (609/512) ≤ (744335037/2000000000)) ∧ ((9281655769/10000000000) ≤ Real.sin (609/512) ∧ Real.sin (609/512) ≤ (928165577/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 17 32 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 16 32 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-9893627831/10000000000) ≤ Real.cos (6135/2048) ∧ Real.cos (6135/2048) ≤ (-989362783/1000000000)) ∧ ((1454691843/10000000000) ≤ Real.sin (6135/2048) ∧ Real.sin (6135/2048) ≤ (363672961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 17 32 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 16 32 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-1232079241/10000000000) ≤ Real.cos (4699/1024) ∧ Real.cos (4699/1024) ≤ (-30801981/250000000)) ∧ ((-9923808783/10000000000) ≤ Real.sin (4699/1024) ∧ Real.sin (4699/1024) ≤ (-4961904391/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 17 32 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 16 32 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((2410076153/2500000000) ≤ Real.cos (12317/2048) ∧ Real.cos (12317/2048) ≤ (9640304613/10000000000)) ∧ ((-265791779/1000000000) ≤ Real.sin (12317/2048) ∧ Real.sin (12317/2048) ≤ (-2657917789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 17 32 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 16 32 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((1308373271/2500000000) ≤ Real.cos (2089/2048) ∧ Real.cos (2089/2048) ≤ (1046698617/2000000000)) ∧ ((8521182437/10000000000) ≤ Real.sin (2089/2048) ∧ Real.sin (2089/2048) ≤ (4260591219/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 17 32 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 16 32 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-5862881877/10000000000) ≤ Real.cos (1125/512) ∧ Real.cos (1125/512) ≤ (-1465720469/2500000000)) ∧ ((405051281/500000000) ≤ Real.sin (1125/512) ∧ Real.sin (1125/512) ≤ (8101025621/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 17 32 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 16 32 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-1238083253/1250000000) ≤ Real.cos (6717/2048) ∧ Real.cos (6717/2048) ≤ (-9904666023/10000000000)) ∧ ((-1377530749/10000000000) ≤ Real.sin (6717/2048) ∧ Real.sin (6717/2048) ≤ (-344382687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 17 32 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 16 32 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-499806481/500000000) ≤ Real.cos (6377/2048) ∧ Real.cos (6377/2048) ≤ (-9996129619/10000000000)) ∧ ((278195327/10000000000) ≤ Real.sin (6377/2048) ∧ Real.sin (6377/2048) ≤ (2173401/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-2197209/3200000) ≤ Real.cos (4767/2048) ∧ Real.cos (4767/2048) ≤ (-1716569531/2500000000)) ∧ ((7270091107/10000000000) ≤ Real.sin (4767/2048) ∧ Real.sin (4767/2048) ≤ (1817522777/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((9984791851/10000000000) ≤ Real.cos (12755/2048) ∧ Real.cos (12755/2048) ≤ (2496197963/2500000000)) ∧ ((-55129999/1000000000) ≤ Real.sin (12755/2048) ∧ Real.sin (12755/2048) ≤ (-551299989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-4926336707/5000000000) ≤ Real.cos (3041/1024) ∧ Real.cos (3041/1024) ≤ (-9852673413/10000000000)) ∧ ((1710212443/10000000000) ≤ Real.sin (3041/1024) ∧ Real.sin (3041/1024) ≤ (427553111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((266454803/400000000) ≤ Real.cos (1393/256) ∧ Real.cos (1393/256) ≤ (1665342519/2500000000)) ∧ ((-1491658791/2000000000) ≤ Real.sin (1393/256) ∧ Real.sin (1393/256) ≤ (-3729146977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((3171752453/10000000000) ≤ Real.cos (639/512) ∧ Real.cos (639/512) ≤ (1585876227/5000000000)) ∧ ((9483669457/10000000000) ≤ Real.sin (639/512) ∧ Real.sin (639/512) ≤ (4741834729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-9965575679/10000000000) ≤ Real.cos (783/256) ∧ Real.cos (783/256) ≤ (-4982787839/5000000000)) ∧ ((829036423/10000000000) ≤ Real.sin (783/256) ∧ Real.sin (783/256) ≤ (103629553/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((-35677809/625000000) ≤ Real.cos (4767/1024) ∧ Real.cos (4767/1024) ≤ (-570844943/10000000000)) ∧ ((-2495923377/2500000000) ≤ Real.sin (4767/1024) ∧ Real.sin (4767/1024) ≤ (-9983693507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((4900641371/5000000000) ≤ Real.cos (12459/2048) ∧ Real.cos (12459/2048) ≤ (9801282743/10000000000)) ∧ ((-1983647297/10000000000) ≤ Real.sin (12459/2048) ∧ Real.sin (12459/2048) ≤ (-30994489/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((4600245869/10000000000) ≤ Real.cos (1119/1024) ∧ Real.cos (1119/1024) ≤ (460024587/1000000000)) ∧ ((8879061771/10000000000) ≤ Real.sin (1119/1024) ∧ Real.sin (1119/1024) ≤ (2219765443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-6454899587/10000000000) ≤ Real.cos (2327/1024) ∧ Real.cos (2327/1024) ≤ (-3227449793/5000000000)) ∧ ((1909421891/2500000000) ≤ Real.sin (2327/1024) ∧ Real.sin (2327/1024) ≤ (1527537513/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-9767991461/10000000000) ≤ Real.cos (1719/512) ∧ Real.cos (1719/512) ≤ (-488399573/500000000)) ∧ ((-2141574847/10000000000) ≤ Real.sin (1719/512) ∧ Real.sin (1719/512) ≤ (-1070787423/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-3429769887/10000000000) ≤ Real.cos (4467/1024) ∧ Real.cos (4467/1024) ≤ (-1714884943/5000000000)) ∧ ((-9393438057/10000000000) ≤ Real.sin (4467/1024) ∧ Real.sin (4467/1024) ≤ (-1174179757/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 17 32 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 16 32 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((1380444891/2500000000) ≤ Real.cos (10849/2048) ∧ Real.cos (10849/2048) ≤ (1104355913/2000000000)) ∧ ((-8337262767/10000000000) ≤ Real.sin (10849/2048) ∧ Real.sin (10849/2048) ≤ (-4168631383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 17 32 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 16 32 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((1987731043/2000000000) ≤ Real.cos (12641/2048) ∧ Real.cos (12641/2048) ≤ (621165951/625000000)) ∧ ((-552976607/5000000000) ≤ Real.sin (12641/2048) ∧ Real.sin (12641/2048) ≤ (-1105953213/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 17 32 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 16 32 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 18 32 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 17 32 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 18 32 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 17 32 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 18 32 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 17 32 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 18 32 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 17 32 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 18 32 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 17 32 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 18 32 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 17 32 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 18 32 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 17 32 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 18 32 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 17 32 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 18 32 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 17 32 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 18 32 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 17 32 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 18 32 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 17 32 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (6887/512) ≤ t) (h4 : t ≤ (13805/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6887/512) ≤ t ∧ t ≤ (13805/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2386852316254964709/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (956889682764231337/102400000000000000) := imul_nn (2386852316254964709/256000000000000000) (956889682764231337/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3187797/1048576) (3210155/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (781/256) (11179/1048576) (by norm_num) hx2
  have hc2r : (-9968462991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9948560599/10000000000) := cos_encl2 _ (781/256) (isub (-9968462991/10000000000) (-9948560599/10000000000) (imul_py (-4979397387/5000000000) (-622389301/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-9668217/10000000000) (9668217/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (160128579/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (20260767/200000000) := sin_encl2 _ (781/256) (iadd (160128579/2000000000) (20260767/200000000) (imul_nn (906814853/10000000000) (113358299/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53085979/5000000000) (53085979/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9968462991/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9948560599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (160128579/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (20260767/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6749924389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6592096921/10000000000) := imul_px (-6749924389/10000000000) (-6592096921/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (265260261/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (685956529/10000000000) := imul_nn (265260261/5000000000) (685956529/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3250075611/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3407903079/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (265260261/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (685956529/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3783071416025427443/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3033268529015106239/204800000000000000) := imul_nn (3783071416025427443/256000000000000000) (3033268529015106239/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (289833/131072) (294231/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (4563/2048) (2199/131072) (by norm_num) hx3
  have hc3r : (-780261489/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5975588887/10000000000) := cos_encl2 _ (4563/2048) (isub (-780261489/1250000000) (-5975588887/10000000000) (imul_py (-6109270293/10000000000) (-3054205253/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-132821619/10000000000) (132821619/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1953314867/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4009682287/5000000000) := sin_encl2 _ (4563/2048) (iadd (1953314867/2500000000) (4009682287/5000000000) (imul_nn (1978938733/2500000000) (791686911/1000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-12811933/1250000000) (12811933/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-780261489/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-5975588887/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1953314867/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4009682287/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-420590641/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-15561801/50000000) := imul_px (-420590641/1250000000) (-15561801/50000000) hp3 hc3 (by norm_num)
  have hi3 : (81390063/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (216137137/500000000) := imul_nn (81390063/200000000) (216137137/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-114649517/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (295542879/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (575002959/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5008699269/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4773704632513131873/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (191377936552723679/10240000000000000) := imul_nn (4773704632513131873/256000000000000000) (191377936552723679/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3188149/524288) (3210315/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12497/2048) (11083/524288) (by norm_num) hx4
  have hc4r : (2449030111/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9874480711/10000000000) := cos_encl2 _ (12497/2048) (isub (2449030111/2500000000) (9874480711/10000000000) (imul_nn (1966840339/2000000000) (491819973/500000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-38081251/10000000000) (38081251/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-125586851/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-398280241/2500000000) := sin_encl2 _ (12497/2048) (iadd (-125586851/625000000) (-398280241/2500000000) (imul_py (-900728271/5000000000) (-900527019/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-103966537/5000000000) (103966537/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2449030111/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9874480711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-125586851/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-398280241/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2150556493/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1131867717/2500000000) := imul_nn (2150556493/5000000000) (1131867717/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (-921309507/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-699480299/10000000000) := imul_px (-921309507/10000000000) (-699480299/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4186463469/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4823013747/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (735742833/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (430921897/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11084198902927221129/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (444365807623300739/20480000000000000) := imul_nn (11084198902927221129/512000000000000000) (444365807623300739/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2935245/1048576) (2986547/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5783/2048) (25651/1048576) (by norm_num) hx5
  have hc5r : (-9575512217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-376790409/400000000) := cos_encl2 _ (5783/2048) (isub (-9575512217/10000000000) (-376790409/400000000) (imul_py (-9499057337/10000000000) (-1899243021/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-477843/62500000) (477843/62500000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1446028899/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (839434531/2500000000) := sin_encl2 _ (5783/2048) (iadd (1446028899/5000000000) (839434531/2500000000) (imul_nn (3124430387/10000000000) (625073107/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-232372589/10000000000) (232372589/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9575512217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-376790409/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1446028899/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (839434531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3872500859/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-905662183/2500000000) := imul_px (-3872500859/10000000000) (-905662183/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (278056693/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1357926707/10000000000) := imul_nn (278056693/2500000000) (1357926707/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (31396261/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (240073003/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4790940937/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5667145677/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12339847464567182327/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (989409578908223429/40960000000000000) := imul_nn (12339847464567182327/512000000000000000) (989409578908223429/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2753383/524288) (2781849/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (10811/2048) (14233/524288) (by norm_num) hx6
  have hc6r : (205403557/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (349701189/625000000) := cos_encl2 _ (10811/2048) (isub (205403557/400000000) (349701189/625000000) (imul_nn (1072833059/2000000000) (2683071327/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-22907637/1000000000) (22907637/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-858395291/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8289491011/10000000000) := sin_encl2 _ (10811/2048) (iadd (-858395291/1000000000) (-8289491011/10000000000) (imul_py (-4219138331/5000000000) (-8435167259/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-18209531/1250000000) (18209531/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (205403557/400000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (349701189/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-858395291/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-8289491011/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1772231749/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2042241991/10000000000) := imul_nn (1772231749/10000000000) (2042241991/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-156656147/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1430442527/5000000000) := imul_px (-156656147/500000000) (-1430442527/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2086194359/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1621303503/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1657817997/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2806260623/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13401483196537508173/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1343164480386044811/51200000000000000) := imul_nn (13401483196537508173/512000000000000000) (1343164480386044811/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092231/1048576) (1154425/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1097/1024) (31097/1048576) (by norm_num) hx7
  have hc7r : (4527494751/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5050260153/10000000000) := cos_encl2 _ (1097/1024) (isub (4527494751/10000000000) (5050260153/10000000000) (imul_nn (2393912131/5000000000) (2394965321/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-260329511/10000000000) (260329511/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1726454897/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2230059751/2500000000) := sin_encl2 _ (1097/1024) (iadd (1726454897/2000000000) (2230059751/2500000000) (imul_nn (4387163317/5000000000) (1755637371/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-142052149/10000000000) (142052149/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (4527494751/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (5050260153/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1726454897/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2230059751/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (285174579/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (169023201/1000000000) := imul_nn (285174579/2000000000) (169023201/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (543723489/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2985444917/10000000000) := imul_nn (543723489/2000000000) (2985444917/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1756033627/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (616604877/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2188217721/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (289585277/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14321113897542591187/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5741338096580487247/204800000000000000) := imul_nn (14321113897542591187/512000000000000000) (5741338096580487247/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (743995/262144) (760517/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (5877/2048) (8261/262144) (by norm_num) hx8
  have hc8r : (-242927609/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4771508817/5000000000) := cos_encl2 _ (5877/2048) (isub (-242927609/250000000) (-4771508817/5000000000) (imul_py (-9632452453/10000000000) (-9627669541/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-84651907/10000000000) (84651907/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (2381351873/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (119591391/400000000) := sin_encl2 _ (5877/2048) (iadd (2381351873/10000000000) (119591391/400000000) (imul_nn (268490141/1000000000) (1343117619/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-303549537/10000000000) (303549537/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-242927609/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4771508817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (2381351873/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (119591391/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3016817119/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1388180051/5000000000) := imul_px (-3016817119/10000000000) (-1388180051/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (692809191/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (232055599/2500000000) := imul_nn (692809191/10000000000) (232055599/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (99050027/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1078239457/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5069244633/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (52499437/78125000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3783071416027025227/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6066537058027763471/204800000000000000) := imul_nn (3783071416027025227/128000000000000000) (6066537058027763471/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2318457/524288) (2353543/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9125/2048) (17543/524288) (by norm_num) hx9
  have hc9r : (-2863718011/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215032569/10000000000) := cos_encl2 _ (9125/2048) (isub (-2863718011/10000000000) (-2215032569/10000000000) (imul_py (-2540086269/10000000000) (-2538664311/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-161815871/5000000000) (161815871/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9757012383/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916322443/2000000000) := sin_encl2 _ (9125/2048) (iadd (-9757012383/10000000000) (-1916322443/2000000000) (imul_py (-9672019529/10000000000) (-9666605069/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-42496427/5000000000) (42496427/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2863718011/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215032569/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9757012383/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1916322443/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-832087559/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-300447337/5000000000) := imul_px (-832087559/10000000000) (-300447337/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2835016779/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2599302527/10000000000) := imul_px (-2835016779/10000000000) (-2599302527/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-21052339/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (19444803/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1117113927/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4120625409/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-136113621/2000000000) (147366373/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (3756622859/1250000000) (11110397221/2000000000) hT hI9 (by norm_num)
  have e3 := icmul (-7488788031/10000000000) (-2704026033/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1367726671/625000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (12572825103/2500000000) := iadd (1367726671/625000000) (12572825103/2500000000) (iadd (29372414767/10000000000) (27849676239/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4541055311/10000000000) (20971523861/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1802773617/10000000000) (-181531013/2000000000) hM hI9 (by norm_num)
  have f3 := icmul (-25515151011/10000000000) (-23393722743/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (19760322497/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (48289448489/10000000000) := isub (19760322497/10000000000) (48289448489/10000000000) (isub (-1816700123/5000000000) (11387148739/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (244113461/10000000000) (91009577/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-38220123667/10000000000) (-6992733009/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-18988005103/5000000000) (-34599626737/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5608871461/5000000000) (-4041368769/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (1055966651/10000000000) (1240319841/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-12458062763/10000000000) (-9138704189/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-182009133339/1000000000) (-1811625404357/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16813964843/10000000000) (25277709961/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (27214901419/2500000000) (37861883869/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-1791568297/2500000000) (-437045813/1000000000) hwi hi9 (by norm_num)
  have hZ := iadd (12711666561/1250000000) (73538538673/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1051663399/5000000000) (-63146387/625000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (7357753893/156250000) (128999736737/2500000000) hw hi9 (by norm_num)
  have hZI := isub (-259051136873/5000000000) (-29494161959/625000000) g3 g4 (by norm_num)
  have hPR2 : (20062522517/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (35320565153/5000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3906486263/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (12537243599/2500000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20062522517/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3906486263/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (9/16) (19/32) (13805/1024) (4874821/16777216) (20062522517/5000000000) (3906486263/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13805/1024) ≤ t) (h4 : t ≤ (3459/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13805/1024) ≤ t ∧ t ≤ (3459/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (956889682761718827/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1198798048779962403/128000000000000000) := imul_nn (956889682761718827/102400000000000000) (1198798048779962403/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1604913/524288) (1616079/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6291/2048) (5583/524288) (by norm_num) hx2
  have hc2r : (-1996613483/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622977813/625000000) := cos_encl2 _ (6291/2048) (isub (-1996613483/2000000000) (-622977813/625000000) (imul_py (-997563901/1000000000) (-9975073413/10000000000) pt24.1 hd2.1 (by norm_num)) (imul_px (-1485681/2000000000) (1485681/2000000000) pt24.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (591318669/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (100476743/1250000000) := sin_encl2 _ (6291/2048) (iadd (591318669/10000000000) (100476743/1250000000) (imul_nn (69754653/1000000000) (697586083/10000000000) pt24.2 hd2.1 (by norm_num)) (imul_nx (-106227861/10000000000) (106227861/10000000000) pt24.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996613483/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-622977813/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (591318669/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (100476743/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1689953363/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6604742597/10000000000) := imul_px (-1689953363/2500000000) (-6604742597/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (48977311/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (544284847/10000000000) := imul_nn (48977311/1250000000) (544284847/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (810046637/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3395257403/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (48977311/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (544284847/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1516634264505039229/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3800099906506067541/256000000000000000) := imul_nn (1516634264505039229/102400000000000000) (3800099906506067541/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1176769/524288) (1194303/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4631/2048) (8767/524288) (by norm_num) hx3
  have hc3r : (-1299527789/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1247781941/2000000000) := cos_encl2 _ (4631/2048) (isub (-1299527789/2000000000) (-1247781941/2000000000) (imul_py (-254748781/400000000) (-50942633/80000000) pt25.1 hd3.1 (by norm_num)) (imul_px (-6445971/500000000) (6445971/500000000) pt25.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (760212209/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7816191929/10000000000) := sin_encl2 _ (4631/2048) (iadd (760212209/1000000000) (7816191929/10000000000) (imul_nn (770861807/1000000000) (7709695949/10000000000) pt25.2 hd3.1 (by norm_num)) (imul_nx (-5324799/500000000) (5324799/500000000) pt25.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1299527789/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1247781941/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (760212209/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7816191929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1751237353/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1624754867/5000000000) := imul_px (-1751237353/5000000000) (-1624754867/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3959533139/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4213224951/10000000000) := imul_nn (3959533139/10000000000) (4213224951/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-131144079/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (145747669/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4351351627/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2378754899/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1913779365524721519/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239759609755838901/12800000000000000) := imul_nn (1913779365524721519/102400000000000000) (239759609755838901/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (401269/65536) (404043/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (12583/2048) (1387/65536) (by norm_num) hx4
  have hc4r : (9871782137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (49663531/50000000) := cos_encl2 _ (12583/2048) (isub (9871782137/10000000000) (49663531/50000000) (imul_nn (9901135209/10000000000) (1237919141/1250000000) pt26.1 hd4.1 (by norm_num)) (imul_nx (-1834567/625000000) (1834567/625000000) pt26.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1596531909/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-588516671/5000000000) := sin_encl2 _ (12583/2048) (iadd (-1596531909/10000000000) (-588516671/5000000000) (imul_py (-1386937933/10000000000) (-693313659/5000000000) pt26.2 hd4.1 (by norm_num)) (imul_px (-26199247/1250000000) (26199247/1250000000) pt26.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9871782137/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (49663531/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1596531909/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-588516671/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4334333227/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4554167381/10000000000) := imul_nn (4334333227/10000000000) (4554167381/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-732013351/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-32299479/625000000) := imul_px (-732013351/10000000000) (-32299479/625000000) hp4 hs4 (by norm_num)
  have hS4 : (4072045069/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (93998301/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (904834569/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2120359067/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4443658076227974087/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (556704573911263041/25600000000000000) := imul_nn (4443658076227974087/204800000000000000) (556704573911263041/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2986335/1048576) (3037857/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5883/2048) (25761/1048576) (by norm_num) hx5
  have hc5r : (-2426395429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1196508859/1250000000) := cos_encl2 _ (5883/2048) (isub (-2426395429/2500000000) (-1196508859/1250000000) (imul_py (-4820140467/5000000000) (-4818685827/5000000000) pt27.1 hd5.1 (by norm_num)) (imul_px (-32650391/5000000000) (32650391/5000000000) pt27.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (96814517/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (72371057/250000000) := sin_encl2 _ (5883/2048) (iadd (96814517/400000000) (72371057/250000000) (imul_nn (2657201531/10000000000) (1329001837/5000000000) pt27.2 hd5.1 (by norm_num)) (imul_nx (-118419303/5000000000) (118419303/5000000000) pt27.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2426395429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1196508859/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (96814517/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (72371057/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-981275797/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3681224317/10000000000) := imul_px (-981275797/2500000000) (-3681224317/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (930822491/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1170723713/10000000000) := imul_nn (930822491/10000000000) (1170723713/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (146941881/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1018690733/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (4550160767/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5411441847/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (4947047894536081081/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1239539200812584151/51200000000000000) := imul_nn (4947047894536081081/204800000000000000) (1239539200812584151/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5563553/1048576) (5620575/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5461/1024) (28511/1048576) (by norm_num) hx6
  have hc6r : (699004989/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (241463379/400000000) := cos_encl2 _ (5461/1024) (isub (699004989/1250000000) (241463379/400000000) (imul_nn (5813237353/10000000000) (2907693517/5000000000) pt28.1 hd6.1 (by norm_num)) (imul_nx (-221197441/10000000000) (221197441/10000000000) pt28.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-8293308963/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7974058587/10000000000) := sin_encl2 _ (5461/1024) (iadd (-8293308963/10000000000) (-7974058587/10000000000) (imul_py (-8135187377/10000000000) (-8132180173/10000000000) pt28.2 hd6.1 (by norm_num)) (imul_px (-79060793/5000000000) (79060793/5000000000) pt28.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (699004989/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (241463379/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-8293308963/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7974058587/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1929935551/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2203339359/10000000000) := imul_nn (1929935551/10000000000) (2203339359/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-3027038573/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-275202241/1000000000) := imul_px (-3027038573/10000000000) (-275202241/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (259609679/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (805507523/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (761561097/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2659419437/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5372657921539140419/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1682725801396352409/64000000000000000) := imul_nn (5372657921539140419/204800000000000000) (1682725801396352409/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (288591/262144) (304049/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2315/2048) (7729/262144) (by norm_num) hx7
  have hc7r : (3994686861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (452994327/1000000000) := cos_encl2 _ (2315/2048) (isub (3994686861/10000000000) (452994327/1000000000) (imul_nn (2130694281/5000000000) (4263241569/10000000000) pt29.1 hd7.1 (by norm_num)) (imul_px (-266701701/10000000000) (266701701/10000000000) pt29.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4458038173/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9171401121/10000000000) := sin_encl2 _ (2315/2048) (iadd (4458038173/5000000000) (9171401121/10000000000) (imul_nn (1130221611/1250000000) (9045704579/10000000000) pt29.2 hd7.1 (by norm_num)) (imul_px (-62848271/5000000000) (62848271/5000000000) pt29.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3994686861/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (452994327/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4458038173/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9171401121/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (157259037/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1516091229/10000000000) := imul_nn (157259037/1250000000) (1516091229/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2807996981/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1534752199/5000000000) := imul_nn (2807996981/10000000000) (1534752199/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (104217179/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4738121321/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (173244767/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1145784767/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5741338096575445661/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7192788292673634693/256000000000000000) := imul_nn (5741338096575445661/204800000000000000) (7192788292673634693/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1521029/524288) (1554043/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3003/1024) (16507/524288) (by norm_num) hx8
  have hc8r : (-9847757013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-971227393/1000000000) := cos_encl2 _ (3003/1024) (isub (-9847757013/10000000000) (-971227393/1000000000) (imul_py (-9782439757/10000000000) (-4888795593/5000000000) pt30.1 hd8.1 (by norm_num)) (imul_px (-8164657/1250000000) (8164657/1250000000) pt30.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (882776581/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2382573889/10000000000) := sin_encl2 _ (3003/1024) (iadd (882776581/5000000000) (2382573889/10000000000) (imul_nn (2073549403/10000000000) (129661103/625000000) pt30.2 hd8.1 (by norm_num)) (imul_nx (-307996241/10000000000) (307996241/10000000000) pt30.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9847757013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-971227393/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (882776581/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2382573889/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-611476029/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2825602013/10000000000) := imul_px (-611476029/2000000000) (-2825602013/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (128413557/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (739704899/10000000000) := imul_nn (128413557/2500000000) (739704899/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (277569583/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (478129827/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4844773403/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3234314367/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1516634264505679781/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7600199813009066949/256000000000000000) := imul_nn (1516634264505679781/51200000000000000) (7600199813009066949/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4707077/1048576) (4777211/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4631/1024) (35067/1048576) (by norm_num) hx9
  have hc9r : (-2216293607/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1558415333/10000000000) := cos_encl2 _ (4631/1024) (isub (-2216293607/10000000000) (-1558415333/10000000000) (imul_py (-1887882323/10000000000) (-1886826617/10000000000) pt31.1 hd9.1 (by norm_num)) (imul_nx (-82102821/2500000000) (82102821/2500000000) pt31.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2470828431/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2437887819/2500000000) := sin_encl2 _ (4631/1024) (iadd (-2470828431/2500000000) (-2437887819/2500000000) (imul_py (-613761139/625000000) (-1226835847/1250000000) pt31.2 hd9.1 (by norm_num)) (imul_nx (-126271/20000000) (126271/20000000) pt31.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2216293607/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1558415333/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2470828431/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2437887819/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-321985323/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-422767361/10000000000) := imul_px (-321985323/5000000000) (-422767361/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1435857573/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-529080729/2000000000) := imul_px (-1435857573/5000000000) (-529080729/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-366401063/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1489751947/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1973058257/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3823225089/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp33 rp34 h1 h2
  have hx10r : (635743744175397671/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3982320918334745271/128000000000000000) := imul_nn (635743744175397671/20480000000000000) (3982320918334745271/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6196487/1048576) (6269689/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6087/1024) (36601/1048576) (by norm_num) hx10
  have hc10r : (4654802837/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (596712751/625000000) := cos_encl2 _ (6087/1024) (isub (4654802837/5000000000) (596712751/625000000) (imul_nn (1178204009/1250000000) (4715688809/5000000000) pt32.1 hd10.1 (by norm_num)) (imul_nx (-58013199/5000000000) (58013199/5000000000) pt32.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1826613711/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2992789793/10000000000) := sin_encl2 _ (6087/1024) (iadd (-1826613711/5000000000) (-2992789793/10000000000) (imul_py (-415502637/1250000000) (-3321996119/10000000000) pt32.2 hd10.1 (by norm_num)) (imul_px (-164603163/5000000000) (164603163/5000000000) pt32.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4654802837/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (596712751/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1826613711/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-2992789793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2965453/12500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2614481131/10000000000) := imul_nn (2965453/12500000) (2614481131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-31262733/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-190662801/2500000000) := imul_px (-31262733/312500000) (-190662801/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2005961337/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2052116539/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (972650801/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (612114777/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-448900493/2500000000) (-814921793/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (13112738581/10000000000) (10338403387/2500000000) hT hI10 (by norm_num)
  have e3 := icmul (2965453/1250000) (2614481131/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (35040760609/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (13336700613/2000000000) := iadd (35040760609/10000000000) (13336700613/2000000000) (iadd (11317136609/10000000000) (8107738351/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (27043258063/10000000000) (11091048607/2000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-53560043/400000000) (-395139387/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-31262733/31250000) (-190662801/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (3506490949/1000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6679831867/1000000000) := isub (3506490949/1000000000) (6679831867/1000000000) (isub (548767949/200000000) (5679424411/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-228767099/2000000000) (-38550889/400000000) hM hr10 (by norm_num)
  have u2 := imul_px (-13517224181/10000000000) (-10281640499/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-3665264919/2500000000) (-2811353181/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (31982873957/10000000000) (883153343/250000000) hT hr10 (by norm_num)
  have v2 := imul_nx (309827051/10000000000) (218839131/5000000000) hM hi10 (by norm_num)
  have hYI := isub (6309039139/2000000000) (35016306669/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-914131546021/5000000000) (-1819778833389/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (210647583/125000000) (25334472657/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-95599187133/2000000000) (-6745585751/156250000) hw hr10 (by norm_num)
  have g2 := imul_px (-1267239767/5000000000) (-642602531/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-480530415199/10000000000) (-216501346563/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (999464811/2500000000) (6623650073/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (138785651829/10000000000) (182900802881/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-178902943637/10000000000) (-33040500439/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9164761711/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (70405677127/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16065898291/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (49924370809/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9164761711/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16065898291/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (3459/256) (1148577/4194304) (9164761711/2500000000) (16065898291/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6887/512) ≤ t) (h4 : t ≤ (3459/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6887/512) ≤ t ∧ t ≤ (3459/256) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (2386852316254964709/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1198798048779962403/128000000000000000) := imul_nn (2386852316254964709/256000000000000000) (1198798048779962403/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3188149/1048576) (3232331/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3135/1024) (22091/1048576) (by norm_num) hx2
  have hc2r : (-4992406193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1243612369/1250000000) := cos_encl2 _ (3135/1024) (isub (-4992406193/5000000000) (-1243612369/1250000000) (imul_py (-4983980863/5000000000) (-2491437403/2500000000) pt35.1 hd2.1 (by norm_num)) (imul_px (-842533/500000000) (842533/500000000) pt35.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (294829079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1009838109/10000000000) := sin_encl2 _ (3135/1024) (iadd (294829079/5000000000) (1009838109/10000000000) (imul_nn (399829691/5000000000) (159967377/2000000000) pt35.2 hd2.1 (by norm_num)) (imul_nx (-26250153/1250000000) (26250153/1250000000) pt35.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4992406193/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1243612369/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (294829079/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1009838109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-661612099/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-403191329/625000000) := imul_px (-661612099/1000000000) (-403191329/625000000) hp2 hc2 (by norm_num)
  have hi2 : (382345917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (669137371/10000000000) := imul_nn (382345917/10000000000) (669137371/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (338387901/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (221808671/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (382345917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (669137371/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp39 rp40 h1 h2
  have hx3r : (3783071416025427443/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3800099906506067541/256000000000000000) := imul_nn (3783071416025427443/256000000000000000) (3800099906506067541/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (289833/131072) (298583/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (4597/2048) (4375/131072) (by norm_num) hx3
  have hc3r : (-6500687163/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373471649/625000000) := cos_encl2 _ (4597/2048) (isub (-6500687163/10000000000) (-373471649/625000000) (imul_py (-3119927389/5000000000) (-6236378769/10000000000) pt38.1 hd3.1 (by norm_num)) (imul_px (-52166477/2000000000) (52166477/2000000000) pt38.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3800864317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4011318497/5000000000) := sin_encl2 _ (4597/2048) (iadd (3800864317/5000000000) (4011318497/5000000000) (imul_nn (3905003129/5000000000) (781435937/1000000000) pt38.2 hd3.1 (by norm_num)) (imul_nx (-26034703/1250000000) (26034703/1250000000) pt38.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6500687163/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-373471649/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3800864317/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4011318497/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1692928677/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3007299517/10000000000) := imul_px (-1692928677/5000000000) (-3007299517/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3825704527/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4178558941/10000000000) := imul_nn (3825704527/10000000000) (4178558941/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-247293/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (541639219/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1052012611/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (605962039/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp42 rp43 h1 h2
  have hx4r : (4773704632513131873/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (239759609755838901/12800000000000000) := imul_nn (4773704632513131873/256000000000000000) (239759609755838901/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3188149/524288) (3232331/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (3135/512) (22091/524288) (by norm_num) hx4
  have hc4r : (9796102187/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4969619441/5000000000) := cos_encl2 _ (3135/512) (isub (9796102187/10000000000) (4969619441/5000000000) (imul_nn (9863288877/10000000000) (308501631/312500000) pt41.1 hd4.1 (by norm_num)) (imul_nx (-6718669/1000000000) (6718669/1000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-125656873/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1177171951/10000000000) := sin_encl2 _ (3135/512) (iadd (-125656873/625000000) (-1177171951/10000000000) (imul_py (-398637173/2500000000) (-1593133227/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-103990319/2500000000) (103990319/2500000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9796102187/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4969619441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-125656873/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1177171951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4118752207/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (545494243/1250000000) := imul_nn (4118752207/10000000000) (545494243/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-882740923/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-123734917/2500000000) := imul_px (-882740923/10000000000) (-123734917/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (4116773863/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4905593163/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3325309521/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1088189161/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp45 rp46 h1 h2
  have hx5r : (11084198902927221129/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (556704573911263041/25600000000000000) := imul_nn (11084198902927221129/512000000000000000) (556704573911263041/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (2935245/1048576) (3037747/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (5833/2048) (51251/1048576) (by norm_num) hx5
  have hc5r : (-9713900141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9419709431/10000000000) := cos_encl2 _ (5833/2048) (isub (-9713900141/10000000000) (-9419709431/10000000000) (imul_py (-9572521827/10000000000) (-1912217549/2000000000) pt44.1 hd5.1 (by norm_num)) (imul_px (-70689157/5000000000) (70689157/5000000000) pt44.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1210608837/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3360420483/10000000000) := sin_encl2 _ (5833/2048) (iadd (1210608837/5000000000) (3360420483/10000000000) (imul_nn (2889091549/10000000000) (180784163/625000000) pt44.2 hd5.1 (by norm_num)) (imul_nx (-3742991/80000000) (3742991/80000000) pt44.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9713900141/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9419709431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1210608837/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (3360420483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3735771873/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3444935463/10000000000) := imul_px (-3735771873/10000000000) (-3444935463/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (442738637/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (323087641/2500000000) := imul_nn (442738637/5000000000) (323087641/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (38100199/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (14606577/100000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (842157359/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (705638401/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp48 rp49 h1 h2
  have hx6r : (12339847464567182327/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1239539200812584151/51200000000000000) := imul_nn (12339847464567182327/512000000000000000) (1239539200812584151/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5506813/1048576) (5620995/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (10867/2048) (57091/1048576) (by norm_num) hx6
  have hc6r : (256763841/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6046114679/10000000000) := cos_encl2 _ (10867/2048) (isub (256763841/500000000) (6046114679/10000000000) (imul_nn (349159339/625000000) (223793683/400000000) pt47.1 hd6.1 (by norm_num)) (imul_nx (-112818151/2500000000) (112818151/2500000000) pt47.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2148257029/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7971507061/10000000000) := sin_encl2 _ (10867/2048) (iadd (-2148257029/2500000000) (-7971507061/10000000000) (imul_py (-8288410111/10000000000) (-4138062533/5000000000) pt47.2 hd6.1 (by norm_num)) (imul_px (-60923601/2000000000) (60923601/2000000000) pt47.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (256763841/500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6046114679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2148257029/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7971507061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (837894091/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (208664851/1000000000) := imul_nn (837894091/5000000000) (208664851/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-741411231/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1300665747/5000000000) := imul_px (-741411231/2500000000) (-1300665747/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (514197543/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (354730621/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1245141871/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1521887857/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp51 rp52 h1 h2
  have hx7r : (13401483196537508173/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1682725801396352409/64000000000000000) := imul_nn (13401483196537508173/512000000000000000) (1682725801396352409/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1092645/1048576) (1216475/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2255/2048) (61915/1048576) (by norm_num) hx7
  have hc7r : (3991978071/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (631612679/1250000000) := cos_encl2 _ (2255/2048) (isub (3991978071/10000000000) (631612679/1250000000) (imul_nn (225924721/500000000) (4526385083/10000000000) pt50.1 hd7.1 (by norm_num)) (imul_px (-526516349/10000000000) (526516349/10000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (345365129/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9184209381/10000000000) := sin_encl2 _ (2255/2048) (iadd (345365129/400000000) (9184209381/10000000000) (imul_nn (8901396533/10000000000) (8916941073/10000000000) pt50.2 hd7.1 (by norm_num)) (imul_px (-66817077/2500000000) (66817077/2500000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3991978071/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (631612679/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (345365129/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9184209381/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (295761507/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (159134409/1000000000) := imul_nn (295761507/2500000000) (159134409/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2558774353/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (723111143/2500000000) := imul_nn (2558774353/10000000000) (723111143/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (16199181/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (51386503/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (59436191/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2968110143/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp54 rp55 h1 h2
  have hx8r : (14321113897542591187/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7192788292673634693/256000000000000000) := imul_nn (14321113897542591187/512000000000000000) (7192788292673634693/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (2976049/1048576) (3108559/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (2971/1024) (66255/1048576) (by norm_num) hx8
  have hc8r : (-2465793997/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2385780551/2500000000) := cos_encl2 _ (2971/1024) (isub (-2465793997/2500000000) (-2385780551/2500000000) (imul_py (-9712843563/10000000000) (-9693454629/10000000000) pt53.1 hd8.1 (by norm_num)) (imul_px (-6013297/400000000) (6013297/400000000) pt53.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (176075407/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2992928983/10000000000) := sin_encl2 _ (2971/1024) (iadd (176075407/1000000000) (2992928983/10000000000) (imul_nn (2374466811/10000000000) (1189608121/5000000000) pt53.2 hd8.1 (by norm_num)) (imul_nx (-613712741/10000000000) (613712741/10000000000) pt53.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2465793997/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2385780551/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (176075407/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (2992928983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2869507047/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-20325863/78125000) := imul_px (-2869507047/10000000000) (-20325863/78125000) hp8 hc8 (by norm_num)
  have hi8 : (480028673/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (217684213/2500000000) := imul_nn (480028673/10000000000) (217684213/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (370329153/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (634234959/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4283944897/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3403478569/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp57 rp58 h1 h2
  have hx9r : (3783071416027025227/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7600199813009066949/256000000000000000) := imul_nn (3783071416027025227/128000000000000000) (7600199813009066949/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (289833/65536) (298583/65536) hx9r (by norm_num)
  have hd9 := dtrig _ (4597/1024) (4375/65536) (by norm_num) hx9
  have hc9r : (-2863864951/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1556889197/10000000000) := cos_encl2 _ (4597/1024) (isub (-2863864951/10000000000) (-1556889197/10000000000) (imul_py (-2212842471/10000000000) (-2207911677/10000000000) pt56.1 hd9.1 (by norm_num)) (imul_nx (-8137781/125000000) (8137781/125000000) pt56.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9899816703/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1197830017/1250000000) := sin_encl2 _ (4597/1024) (iadd (-9899816703/10000000000) (-1197830017/1250000000) (imul_py (-975209353/1000000000) (-9730363309/10000000000) pt56.2 hd9.1 (by norm_num)) (imul_nx (-147723173/10000000000) (147723173/10000000000) pt56.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-2863864951/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1556889197/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9899816703/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1197830017/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-155382193/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-197163229/5000000000) := imul_px (-155382193/2000000000) (-197163229/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-671407021/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2427076089/10000000000) := imul_px (-671407021/2500000000) (-2427076089/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-101645453/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1071306689/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1598316813/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (4379881049/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp60 rp61 h1 h2
  have hx10r : (1585790353544354857/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3982320918334745271/128000000000000000) := imul_nn (1585790353544354857/51200000000000000) (3982320918334745271/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3061697/524288) (3135039/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12103/2048) (36671/524288) (by norm_num) hx10
  have hc10r : (1806500057/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (76525747/80000000) := cos_encl2 _ (12103/2048) (isub (1806500057/2000000000) (76525747/80000000) (imul_nn (1160965261/1250000000) (2327624143/2500000000) pt59.1 hd10.1 (by norm_num)) (imul_nx (-255221803/10000000000) (255221803/10000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-4300141919/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1494391199/5000000000) := sin_encl2 _ (12103/2048) (iadd (-4300141919/10000000000) (-1494391199/5000000000) (imul_py (-57014453/156250000) (-145599973/400000000) pt59.2 hd10.1 (by norm_num)) (imul_px (-651216927/10000000000) (651216927/10000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1806500057/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (76525747/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-4300141919/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1494391199/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (535485453/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (243763033/1000000000) := imul_nn (535485453/2500000000) (243763033/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (-1095804409/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-177187871/2500000000) := imul_px (-1095804409/10000000000) (-177187871/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (5423/31250) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1145060927/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (125628101/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (734225913/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11r : (8257152371877963979/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8294319748612650717/256000000000000000) := imul_nn (8257152371877963979/256000000000000000) (8294319748612650717/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (439615/524288) (515777/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (933/1024) (38081/524288) (by norm_num) hx11
  have hc11r : (2769196623/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6702460707/10000000000) := cos_encl2 _ (933/1024) (isub (2769196623/5000000000) (6702460707/10000000000) (imul_nn (6112343991/10000000000) (3064254981/5000000000) pt62.1 hd11.1 (by norm_num)) (imul_px (-114790149/2000000000) (114790149/2000000000) pt62.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (3718002101/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8347121539/10000000000) := sin_encl2 _ (933/1024) (iadd (3718002101/5000000000) (8347121539/10000000000) (imul_nn (3940570411/5000000000) (7901984919/10000000000) pt62.2 hd11.1 (by norm_num)) (imul_px (-22256831/500000000) (22256831/500000000) pt62.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2769196623/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (6702460707/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (3718002101/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (8347121539/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (618704209/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (322803083/2000000000) := imul_nn (618704209/5000000000) (322803083/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (415344929/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (502516293/2500000000) := imul_nn (415344929/2500000000) (502516293/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1486384209/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (6194259123/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (54097303/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5681194737/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp66 rp67 h1 h2
  have hx12r : (17113552097083502881/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8595292101619780887/256000000000000000) := imul_nn (17113552097083502881/512000000000000000) (8595292101619780887/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2106095/1048576) (2264337/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1067/512) (79121/1048576) (by norm_num) hx12
  have hc12r : (-2783464311/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2119118587/5000000000) := cos_encl2 _ (1067/512) (isub (-2783464311/5000000000) (-2119118587/5000000000) (imul_py (-490957113/1000000000) (-2447797333/5000000000) pt65.1 hd12.1 (by norm_num)) (imul_px (-164339373/2500000000) (164339373/2500000000) pt65.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (8316581793/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (283821637/312500000) := sin_encl2 _ (1067/512) (iadd (8316581793/10000000000) (283821637/312500000) (imul_nn (8687036751/10000000000) (4355918713/5000000000) pt65.2 hd12.1 (by norm_num)) (imul_nx (-185227479/5000000000) (185227479/5000000000) pt65.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2783464311/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2119118587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (8316581793/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (283821637/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-636534771/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-112100271/1250000000) := imul_px (-636534771/5000000000) (-112100271/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (439942851/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1038489137/5000000000) := imul_nn (439942851/2500000000) (1038489137/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (424924719/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1059491391/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (980915881/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7758173011/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp69 rp70 h1 h2
  have hx13r : (17664806224831145313/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (887215982746254537/25600000000000000) := imul_nn (17664806224831145313/512000000000000000) (887215982746254537/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3235085/1048576) (3398387/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3239/1024) (81651/1048576) (by norm_num) hx13
  have hc13r : (-2002885097/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990128919/2000000000) := cos_encl2 _ (3239/1024) (isub (-2002885097/2000000000) (-1990128919/2000000000) (imul_py (-9997690283/10000000000) (-9967379797/10000000000) pt68.1 hd13.1 (by norm_num)) (imul_nx (-8367601/5000000000) (8367601/5000000000) pt68.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-496710527/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (141060011/2500000000) := sin_encl2 _ (3239/1024) (iadd (-496710527/5000000000) (141060011/2500000000) (imul_py (-53729073/2500000000) (-107132359/5000000000) pt68.2 hd13.1 (by norm_num)) (imul_nx (-389252381/5000000000) (389252381/5000000000) pt68.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2002885097/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1990128919/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-496710527/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (141060011/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-272981057/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-500698489/2500000000) := imul_px (-272981057/1250000000) (-500698489/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-216635597/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (61521989/5000000000) := imul_px (-216635597/10000000000) (61521989/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-24207479/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3294662999/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3707027927/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (7881216989/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-334614211/2500000000) (196685767/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (49863869791/10000000000) (26622196841/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-3548753741/1250000000) (-6509080357/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (20135383019/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (80649151703/10000000000) := iadd (20135383019/10000000000) (80649151703/10000000000) (iadd (48525412947/10000000000) (106685473131/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3270846479/5000000000) (44516559819/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1600872201/5000000000) (-86883467/625000000) hM hI13 (by norm_num)
  have f3 := icmul (-2816262761/10000000000) (799785857/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-16877823/25000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (25267283491/5000000000) := isub (-16877823/25000000) (25267283491/5000000000) (isub (-2575778743/5000000000) (47718304221/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (751047733/10000000000) (221797109/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1463559629/5000000000) (2660057/16000000) hT hi13 (by norm_num)
  have hY := iadd (-87042861/400000000) (2549724061/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29507546131/10000000000) (-6734981433/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (-49986617/10000000000) (22002053/2500000000) hM hi13 (by norm_num)
  have hYI := isub (-29595554343/10000000000) (-5377987823/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-457051124573/2500000000) (-1811566810607/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5044189453/2000000000) (3459/1024) hT h2s (by norm_num)
  have g1 := imul_nx (362819505917/10000000000) (79850431417/2000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-146355963/2000000000) (415633907/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (181043863051/5000000000) (24979236937/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7376886533/10000000000) (-2525618037/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (-22494955407/10000000000) (39605417293/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-23491151913/5000000000) (17443719333/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4236319231/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (42149580243/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3196335871/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (16361040717/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4236319231/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3196335871/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (5/8) (3459/256) (914653/4194304) (4236319231/2000000000) (3196335871/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (13867/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (13867/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4805935976418542539/512000000000000000) := imul_nn (1198798048776814713/128000000000000000) (4805935976418542539/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3231855/1048576) (3254161/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3167/1024) (11153/1048576) (by norm_num) hx2
  have hc2r : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495582573/2500000000) := cos_encl2 _ (3167/1024) (isub (-9993276299/10000000000) (-2495582573/2500000000) (imul_py (-2497021447/2500000000) (-9987520803/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5190511/10000000000) (5190511/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (594234839/10000000000) := sin_encl2 _ (3167/1024) (iadd (190867043/5000000000) (594234839/10000000000) (imul_nn (24398533/500000000) (97599653/2000000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-53118287/5000000000) (53118287/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2495582573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (594234839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-220822347/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1726830319/2500000000) := imul_px (-220822347/312500000) (-1726830319/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (264142729/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (6565431/156250000) := imul_nn (264142729/10000000000) (6565431/156250000) hp2 hs2 (by norm_num)
  have hS2 : (91677653/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (773169681/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (264142729/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (6565431/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15234456606973009133/1024000000000000000) := imul_nn (1900049953249884351/128000000000000000) (15234456606973009133/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2423363/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4699/2048) (17475/1048576) (by norm_num) hx3
  have hc3r : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1623834351/2500000000) := cos_encl2 _ (4699/2048) (isub (-1686509893/2500000000) (-1623834351/2500000000) (imul_py (-103455441/156250000) (-413764297/625000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-31222837/2500000000) (31222837/2500000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802184253/5000000000) := sin_encl2 _ (4699/2048) (iadd (7382638873/10000000000) (3802184253/5000000000) (imul_nn (3746491673/5000000000) (7494024033/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-110344473/10000000000) (110344473/10000000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1623834351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3802184253/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-38948289/100000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-452940291/1250000000) := imul_px (-38948289/100000000) (-452940291/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (4118516889/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (878077097/2000000000) := imul_nn (4118516889/10000000000) (878077097/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-240286001/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-132710901/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2191329809/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4810573069/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961187195283092813/51200000000000000) := imul_nn (2397596097555237861/128000000000000000) (961187195283092813/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6508745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12669/2048) (22217/1048576) (by norm_num) hx4
  have hc4r : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994679589/2000000000) := cos_encl2 _ (12669/2048) (isub (9930060719/10000000000) (1994679589/2000000000) (imul_nn (4975306159/5000000000) (4976423173/5000000000) pt77.1 hd4.1 (by norm_num)) (imul_nx (-20551599/10000000000) (20551599/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758877569/10000000000) := sin_encl2 _ (12669/2048) (iadd (-147606597/1250000000) (-758877569/10000000000) (imul_py (-484987017/5000000000) (-969756311/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-105439371/5000000000) (105439371/5000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994679589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-758877569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (297157991/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2493350081/5000000000) := imul_nn (297157991/625000000) (2493350081/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-590426529/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-363351709/10000000000) := imul_px (-590426529/10000000000) (-363351709/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (948345963/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2227928279/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3792233089/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (55590267/125000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2231807553173600633/102400000000000000) := imul_nn (5567045739106324653/256000000000000000) (2231807553173600633/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1518523/524288) (1544261/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2991/1024) (12869/524288) (by norm_num) hx5
  have hc5r : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303149549/312500000) := cos_encl2 _ (2991/1024) (isub (-122639867/125000000) (-303149549/312500000) (imul_py (-9757457157/10000000000) (-9754517771/10000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-53732203/10000000000) (53732203/10000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1214286931/5000000000) := sin_encl2 _ (2991/1024) (iadd (974453887/5000000000) (1214286931/5000000000) (imul_nn (1094205547/5000000000) (1094535271/5000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-5987583/250000000) (5987583/250000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-303149549/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1214286931/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1096924743/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4125522089/10000000000) := imul_px (-1096924743/2500000000) (-4125522089/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (828825873/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1086091671/10000000000) := imul_nn (828825873/10000000000) (1086091671/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-7428939/125000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (330334469/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2310529481/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5533313031/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4969265711959556063/204800000000000000) := imul_nn (6197696004056611539/256000000000000000) (4969265711959556063/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5620339/1048576) (5677453/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11033/2048) (28557/1048576) (by norm_num) hx6
  have hc6r : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6460201873/10000000000) := cos_encl2 _ (11033/2048) (isub (3016293193/5000000000) (6460201873/10000000000) (imul_nn (1561308921/2500000000) (249902103/400000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-106324649/5000000000) (106324649/5000000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-954395549/1250000000) := sin_encl2 _ (11033/2048) (iadd (-7978352709/10000000000) (-954395549/1250000000) (imul_py (-3904103189/5000000000) (-7805310723/10000000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-170146331/10000000000) (170146331/10000000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6460201873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-954395549/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2328683923/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2637367237/10000000000) := imul_nn (2328683923/10000000000) (2637367237/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-814287481/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2947307081/10000000000) := imul_px (-814287481/2500000000) (-2947307081/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1734368803/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1483850853/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (681954519/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (51720119/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp87 rp88 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6745984009240595217/256000000000000000) := imul_nn (6730903205579096961/256000000000000000) (6745984009240595217/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1278277/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (609/512) (31045/1048576) (by norm_num) hx7
  have hc7r : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996475489/10000000000) := cos_encl2 _ (609/512) (isub (3445243737/10000000000) (3996475489/10000000000) (imul_nn (3720044041/10000000000) (744335037/2000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-17175019/625000000) (17175019/625000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878368547/2000000000) := sin_encl2 _ (609/512) (iadd (4583700411/5000000000) (1878368547/2000000000) (imul_nn (9277587787/10000000000) (928165577/1000000000) pt86.2 hd7.1 (by norm_num)) (imul_px (-22037393/2000000000) (22037393/2000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3996475489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1878368547/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1225353531/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1510526323/10000000000) := imul_nn (1225353531/10000000000) (1510526323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (407565757/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (443723029/1250000000) := imul_nn (407565757/1250000000) (443723029/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1479861167/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4478228029/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2312217547/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3067895091/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28835615858486641309/1024000000000000000) := imul_nn (7192788292667318559/256000000000000000) (28835615858486641309/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (777017/262144) (793543/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6135/2048) (8263/262144) (by norm_num) hx8
  have hc8r : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842859741/10000000000) := cos_encl2 _ (6135/2048) (isub (-1987896189/2000000000) (-9842859741/10000000000) (imul_py (-9893627831/10000000000) (-1977742571/2000000000) pt89.1 hd8.1 (by norm_num)) (imul_px (-22926557/5000000000) (22926557/5000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1766547339/10000000000) := sin_encl2 _ (6135/2048) (iadd (1142113683/10000000000) (1766547339/10000000000) (imul_nn (726984589/5000000000) (363672961/2500000000) pt89.2 hd8.1 (by norm_num)) (imul_nx (-62371099/2000000000) (62371099/2000000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842859741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1766547339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-351413861/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3261028219/10000000000) := imul_px (-351413861/1000000000) (-3261028219/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (75678513/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (312284527/5000000000) := imul_nn (75678513/2000000000) (312284527/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-138604069/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (121719981/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (5002827659/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1690089809/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30468913213933718237/1024000000000000000) := imul_nn (1900049953250686839/64000000000000000) (30468913213933718237/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2423363/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4699/1024) (17475/524288) (by norm_num) hx9
  have hc9r : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-900625199/10000000000) := cos_encl2 _ (4699/1024) (isub (-390712223/2500000000) (-900625199/10000000000) (imul_py (-1232079241/10000000000) (-24627897/200000000) pt92.1 hd9.1 (by norm_num)) (imul_nx (-330769651/10000000000) (330769651/10000000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938615011/5000000000) := sin_encl2 _ (4699/1024) (iadd (-1992975023/2000000000) (-4938615011/5000000000) (imul_py (-9923808783/10000000000) (-4959148177/5000000000) pt92.2 hd9.1 (by norm_num)) (imul_nx (-10266583/2500000000) (10266583/2500000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-900625199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938615011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-13023747/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-140143357/5000000000) := imul_px (-13023747/250000000) (-140143357/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3321626623/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3073927259/10000000000) := imul_px (-3321626623/10000000000) (-3073927259/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-268841539/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (117114137/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (420300259/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3686431977/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (796464183666316749/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15964973742280402623/512000000000000000) := imul_nn (796464183666316749/25600000000000000) (15964973742280402623/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1567395/262144) (1585757/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12317/2048) (9181/262144) (by norm_num) hx10
  have hc10r : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946678433/2000000000) := cos_encl2 _ (12317/2048) (isub (9541304699/10000000000) (1946678433/2000000000) (imul_nn (9634392251/10000000000) (9640304613/10000000000) pt95.1 hd10.1 (by norm_num)) (imul_nx (-1454493/156250000) (1454493/156250000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1159328929/5000000000) := sin_encl2 _ (12317/2048) (iadd (-299554763/1000000000) (-1159328929/5000000000) (imul_py (-265791779/1000000000) (-1328143849/5000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-4220373/125000000) (4220373/125000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1946678433/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1159328929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2807743987/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (307797029/1000000000) := imul_nn (2807743987/10000000000) (307797029/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (-925074/9765625) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-682317341/10000000000) := imul_px (-925074/9765625) (-682317341/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1732377831/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2007441693/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (36696263/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (751028659/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (4147159874303162103/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33251613747907380021/1024000000000000000) := imul_nn (4147159874303162103/128000000000000000) (33251613747907380021/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1031463/1048576) (1107673/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2089/2048) (38105/1048576) (by norm_num) hx11
  have hc11r : (4920379741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5543150809/10000000000) := cos_encl2 _ (2089/2048) (isub (4920379741/10000000000) (5543150809/10000000000) (imul_nn (1046007493/2000000000) (1046698617/2000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-77414431/2500000000) (77414431/2500000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8325372111/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (108892079/125000000) := sin_encl2 _ (2089/2048) (iadd (8325372111/10000000000) (108892079/125000000) (imul_nn (8515555993/10000000000) (4260591219/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_px (-95091941/5000000000) (95091941/5000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (4920379741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (5543150809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8325372111/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (108892079/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (17205549/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (167132353/1000000000) := imul_nn (17205549/125000000) (167132353/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (93158727/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (525315367/2000000000) := imul_nn (93158727/400000000) (525315367/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (3108821751/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1421551729/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (612578687/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5630691471/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12r : (8595292101613450917/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34458200512622579231/1024000000000000000) := imul_nn (8595292101613450917/256000000000000000) (34458200512622579231/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1132163/524288) (1171837/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1125/512) (19837/524288) (by norm_num) hx12
  have hc12r : (-6169392889/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1110434861/2000000000) := cos_encl2 _ (1125/512) (isub (-6169392889/10000000000) (-1110434861/2000000000) (imul_py (-5862881877/10000000000) (-5858685317/10000000000) pt101.1 hd12.1 (by norm_num)) (imul_px (-76627753/2500000000) (76627753/2500000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1574679719/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8322854059/10000000000) := sin_encl2 _ (1125/512) (iadd (1574679719/2000000000) (8322854059/10000000000) (imul_nn (8095227033/10000000000) (8101025621/10000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-110914219/5000000000) (110914219/5000000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-6169392889/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1110434861/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1574679719/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (8322854059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-890475697/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1483022691/10000000000) := imul_px (-890475697/5000000000) (-1483022691/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (105151857/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2402602461/10000000000) := imul_nn (105151857/500000000) (2402602461/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (1327870357/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (168127369/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (206637223/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2008323483/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13r : (8872159827456211941/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3556815273993151681/102400000000000000) := imul_nn (8872159827456211941/256000000000000000) (3556815273993151681/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (424797/131072) (434979/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (6717/2048) (5091/131072) (by norm_num) hx13
  have hc13r : (-9958171037/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843689709/10000000000) := cos_encl2 _ (6717/2048) (isub (-9958171037/10000000000) (-9843689709/10000000000) (imul_py (-1238083253/1250000000) (-4948597361/5000000000) pt104.1 hd13.1 (by norm_num)) (imul_nx (-53505013/10000000000) (53505013/10000000000) pt104.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-352448067/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-991782061/10000000000) := sin_encl2 _ (6717/2048) (iadd (-352448067/2000000000) (-991782061/10000000000) (imul_py (-1377530749/10000000000) (-1376491647/10000000000) pt104.2 hd13.1 (by norm_num)) (imul_nx (-192354793/5000000000) (192354793/5000000000) pt104.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-9958171037/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-9843689709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-352448067/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-991782061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-690475299/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2519853551/10000000000) := imul_px (-690475299/2500000000) (-2519853551/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-488757793/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-253883007/10000000000) := imul_px (-488757793/10000000000) (-253883007/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1434030839/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (841665337/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2338586391/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (311176437/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-841665337/10000000000) (35850771/500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (2527865727/400000000) (10534872197/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-8976178887/2500000000) (-32758096163/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2645026229/1000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (73307641227/10000000000) := iadd (2645026229/1000000000) (73307641227/10000000000) (iadd (31177488919/5000000000) (10606573739/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19419634419/10000000000) (22795650837/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-3889705463/10000000000) (-2192424741/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-6353851309/10000000000) (-3300479091/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-13926730587/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (33039207609/10000000000) := isub (-13926730587/10000000000) (33039207609/10000000000) (isub (-8613604839/5000000000) (266853563/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (147647669/1250000000) (690475299/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1323750843/2000000000) (-686079157/2000000000) hT hi13 (by norm_num)
  have hY := iadd (-5437572863/10000000000) (-2049445187/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-37401644419/10000000000) (-4255944059/1250000000) hT hr13 (by norm_num)
  have v2 := imul_nx (119007659/10000000000) (244378897/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-9411505829/2500000000) (-34166560131/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-114781985879/625000000) (-1828009185791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4231872559/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (460631543807/10000000000) (253613203263/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-413672139/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (115054467917/2500000000) (253613203263/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2337602777/10000000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_nx (46410046891/10000000000) (11220118019/1250000000) hw hi13 (by norm_num)
  have hZI := isub (-92098546929/10000000000) (-46410046891/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7606274861/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (79277878983/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2566174177/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (51564718967/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7606274861/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2566174177/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (17/32) (13867/1024) (4653165/16777216) (7606274861/2500000000) (2566174177/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13867/1024) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13867/1024) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (4805935976405923569/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (4805935976405923569/512000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3253883/1048576) (3276165/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6377/2048) (11141/1048576) (by norm_num) hx2
  have hc2r : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996304801/5000000000) := cos_encl2 _ (6377/2048) (isub (-4999542707/5000000000) (-4996304801/5000000000) (imul_py (-499806481/500000000) (-2498891349/2500000000) pt107.1 hd2.1 (by norm_num)) (imul_px (-1477897/5000000000) (1477897/5000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (192201531/5000000000) := sin_encl2 _ (6377/2048) (iadd (17197189/1000000000) (192201531/5000000000) (imul_nn (34772453/1250000000) (2173401/78125000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-53103867/5000000000) (53103867/5000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4996304801/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (192201531/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7070422769/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3457217047/5000000000) := imul_px (-7070422769/10000000000) (-3457217047/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (118996773/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (67953519/2500000000) := imul_nn (118996773/10000000000) (67953519/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (2929577231/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1542782953/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (118996773/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (67953519/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (7617228303473878663/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (7617228303473878663/512000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2423241/1048576) (2458167/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4767/2048) (17463/1048576) (by norm_num) hx3
  have hc3r : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6744249717/10000000000) := cos_encl2 _ (4767/2048) (isub (-6987354329/10000000000) (-6744249717/10000000000) (imul_py (-2197209/3200000) (-6865325921/10000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-30269051/2500000000) (30269051/2500000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1476888441/2000000000) := sin_encl2 _ (4767/2048) (iadd (7154731807/10000000000) (1476888441/2000000000) (imul_nn (908635363/1250000000) (1817522777/2500000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-114351097/10000000000) (114351097/10000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6744249717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1476888441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-50426901/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3762381831/10000000000) := imul_px (-50426901/125000000) (-3762381831/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3991375481/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4263410939/10000000000) := imul_nn (3991375481/10000000000) (4263410939/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1104574849/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-27072637/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2055186127/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (907045003/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (9611871952818295293/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (9611871952818295293/512000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6508317/1048576) (6552803/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12755/2048) (22243/1048576) (by norm_num) hx4
  have hc4r : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998243173/5000000000) := cos_encl2 _ (12755/2048) (isub (9970850911/10000000000) (4998243173/5000000000) (imul_nn (1996509081/2000000000) (2496197963/2500000000) pt109.1 hd4.1 (by norm_num)) (imul_nx (-5847247/5000000000) (5847247/5000000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169686389/5000000000) := sin_encl2 _ (12755/2048) (iadd (-152620633/2000000000) (-169686389/5000000000) (imul_py (-55129999/1000000000) (-551175953/10000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-8472127/400000000) (8472127/400000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4998243173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-169686389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4774058261/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (999648873/2000000000) := imul_nn (4774058261/10000000000) (999648873/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-190775837/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-162492191/10000000000) := imul_px (-190775837/5000000000) (-162492191/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (917370853/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (108035711/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (186441029/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (546591603/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (22318075531710726789/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (22318075531710726789/1024000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (772089/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3041/1024) (6407/262144) (by norm_num) hx5
  have hc5r : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4903965879/5000000000) := cos_encl2 _ (3041/1024) (isub (-2473618079/2500000000) (-4903965879/5000000000) (imul_py (-4926336707/5000000000) (-492486533/500000000) pt110.1 hd5.1 (by norm_num)) (imul_px (-20899451/5000000000) (20899451/5000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (487754831/2500000000) := sin_encl2 _ (3041/1024) (iadd (367223691/2500000000) (487754831/2500000000) (imul_nn (427425411/2500000000) (427553111/2500000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-1505043/62500000) (1505043/62500000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4903965879/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (487754831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4424944257/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4171088911/10000000000) := imul_px (-4424944257/10000000000) (-4171088911/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (24987493/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (436261353/5000000000) := imul_nn (24987493/400000000) (436261353/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-151092169/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (150339529/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (870701581/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (524525553/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (24846328559772486907/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (24846328559772486907/1024000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5677125/1048576) (5734331/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1393/256) (28603/1048576) (by norm_num) hx6
  have hc6r : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343240851/500000000) := cos_encl2 _ (1393/256) (isub (6455444813/10000000000) (343240851/500000000) (imul_nn (6658891757/10000000000) (1665342519/2500000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-6357717/312500000) (6357717/312500000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7273810649/10000000000) := sin_encl2 _ (1393/256) (iadd (-1910000613/2500000000) (-7273810649/10000000000) (imul_py (-1491658791/2000000000) (-3727759573/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_px (-181708497/10000000000) (181708497/10000000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (343240851/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7273810649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (622978669/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1401275367/5000000000) := imul_nn (622978669/2500000000) (1401275367/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-623803793/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-701954553/2500000000) := imul_px (-623803793/2000000000) (-701954553/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1736453831/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2952890263/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61724447/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1218718659/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp87 rp88 h1 h2
  have hx7r : (26983936036937073593/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (26983936036937073593/1024000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (638803/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (639/512) (15533/524288) (by norm_num) hx7
  have hc7r : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (431590459/1250000000) := cos_encl2 _ (639/512) (isub (180586827/625000000) (431590459/1250000000) (imul_nn (63407209/200000000) (1585876227/5000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-140485609/5000000000) (140485609/5000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9577638481/10000000000) := sin_encl2 _ (639/512) (iadd (586596143/625000000) (9577638481/10000000000) (imul_nn (9479507311/10000000000) (4741834729/5000000000) pt112.2 hd7.1 (by norm_num)) (imul_px (-93969023/10000000000) (93969023/10000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (431590459/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9577638481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1027655391/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1305007377/10000000000) := imul_nn (1027655391/10000000000) (1305007377/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (417263747/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3620008449/10000000000) := imul_nn (417263747/1250000000) (3620008449/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1382054611/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (106447441/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1143149729/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (6057445767/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp90 rp91 h1 h2
  have hx8r : (28835615858461320167/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (28835615858461320167/1024000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1587039/524288) (1620129/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (783/256) (16545/524288) (by norm_num) hx8
  have hc8r : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934451599/10000000000) := cos_encl2 _ (783/256) (isub (-9991737651/10000000000) (-9934451599/10000000000) (imul_py (-9965575679/10000000000) (-9960613571/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_px (-6540493/2500000000) (6540493/2500000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (45740837/400000000) := sin_encl2 _ (783/256) (iadd (128534781/2500000000) (45740837/400000000) (imul_nn (6628989/80000000) (103629553/1250000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-314484501/10000000000) (314484501/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9934451599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (45740837/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3532614153/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-822843357/2500000000) := imul_px (-3532614153/10000000000) (-822843357/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (170338929/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (50536983/1250000000) := imul_nn (170338929/10000000000) (50536983/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-768504931/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (241631053/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (948587569/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6461741631/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (7617228303477095807/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15268513587915584339/512000000000000000) := imul_nn (7617228303477095807/256000000000000000) (15268513587915584339/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4846483/1048576) (4916333/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4767/1024) (34925/1048576) (by norm_num) hx9
  have hc9r : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7437521/312500000) := cos_encl2 _ (4767/1024) (isub (-451686289/5000000000) (-7437521/312500000) (imul_py (-35677809/625000000) (-285264153/5000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-166263817/5000000000) (166263817/5000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959142569/10000000000) := sin_encl2 _ (4767/1024) (iadd (-2500676671/2500000000) (-9959142569/10000000000) (imul_py (-2495923377/2500000000) (-1995631149/2000000000) pt114.2 hd9.1 (by norm_num)) (imul_nx (-2376647/1250000000) (2376647/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7437521/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9959142569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-301124337/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-3703451/500000000) := imul_px (-301124337/10000000000) (-3703451/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-104194911/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3099419549/10000000000) := imul_px (-104194911/312500000) (-3099419549/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-267407317/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (111556899/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1408700693/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1681161041/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (3192994748453545637/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8000331905610912081/256000000000000000) := imul_nn (3192994748453545637/102400000000000000) (8000331905610912081/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (198195/32768) (200493/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (12459/2048) (1149/32768) (by norm_num) hx10
  have hc10r : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974167747/2000000000) := cos_encl2 _ (12459/2048) (isub (9725701249/10000000000) (1974167747/2000000000) (imul_nn (9795257241/10000000000) (9801282743/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_nx (-8694499/1250000000) (8694499/1250000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1638748803/10000000000) := sin_encl2 _ (12459/2048) (iadd (-232732631/1000000000) (-1638748803/10000000000) (imul_py (-1983647297/10000000000) (-247803477/1250000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-343679013/10000000000) (343679013/10000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1974167747/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1638748803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2862006829/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (780358683/2500000000) := imul_nn (2862006829/10000000000) (780358683/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-367982771/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-19289551/400000000) := imul_px (-367982771/5000000000) (-19289551/400000000) hp10 hs10 (by norm_num)
  have hS10 : (1792377561/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1003472481/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (672735151/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2880083307/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp99 rp100 h1 h2
  have hx11r : (16625806873941008639/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16662974250682078587/512000000000000000) := imul_nn (16625806873941008639/512000000000000000) (16662974250682078587/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (553831/524288) (592025/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1119/1024) (19097/524288) (by norm_num) hx11
  have hc11r : (427377757/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923662471/10000000000) := cos_encl2 _ (1119/1024) (isub (427377757/1000000000) (4923662471/10000000000) (imul_nn (4597194171/10000000000) (460024587/1000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-323416601/10000000000) (323416601/10000000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4352804659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4523312029/5000000000) := sin_encl2 _ (1119/1024) (iadd (4352804659/5000000000) (4523312029/5000000000) (imul_nn (2218292901/2500000000) (2219765443/2500000000) pt116.2 hd11.1 (by norm_num)) (imul_px (-83781143/5000000000) (83781143/5000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (427377757/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4923662471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4352804659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4523312029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1195561209/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1484540693/10000000000) := imul_nn (1195561209/10000000000) (1484540693/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (608834259/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2727660887/10000000000) := imul_nn (608834259/2500000000) (2727660887/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (298793877/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5498430617/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3108072187/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2803872097/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp102 rp103 h1 h2
  have hx12r : (34458200512597202621/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17267616309383017457/512000000000000000) := imul_nn (34458200512597202621/1024000000000000000) (17267616309383017457/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2343207/1048576) (2422489/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2327/1024) (39641/1048576) (by norm_num) hx12
  have hc12r : (-3371819669/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3080773601/5000000000) := cos_encl2 _ (2327/1024) (isub (-3371819669/5000000000) (-3080773601/5000000000) (imul_py (-6454899587/10000000000) (-6450286953/10000000000) pt117.1 hd12.1 (by norm_num)) (imul_px (-288739751/10000000000) (288739751/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (7388204797/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3940856243/5000000000) := sin_encl2 _ (2327/1024) (iadd (7388204797/10000000000) (3940856243/5000000000) (imul_nn (3816114859/5000000000) (1527537513/2000000000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-244024921/10000000000) (244024921/10000000000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-3371819669/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-3080773601/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (7388204797/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3940856243/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-389344433/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-329158049/2000000000) := imul_px (-389344433/2000000000) (-329158049/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1973438649/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1137627891/5000000000) := imul_nn (1973438649/10000000000) (1137627891/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (208243321/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (963160093/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1270377709/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (985374997/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp105 rp106 h1 h2
  have hx13r : (35568152739906126333/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1782383308500642607/51200000000000000) := imul_nn (35568152739906126333/1024000000000000000) (1782383308500642607/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3479793/1048576) (3561231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1719/512) (40719/1048576) (by norm_num) hx13
  have hc13r : (-9851154519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4838731727/5000000000) := cos_encl2 _ (1719/512) (isub (-9851154519/10000000000) (-4838731727/5000000000) (imul_py (-9767991461/10000000000) (-610039157/625000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-41581529/5000000000) (41581529/5000000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2520891983/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-440160747/2500000000) := sin_encl2 _ (1719/512) (iadd (-2520891983/10000000000) (-440160747/2500000000) (imul_py (-2141574847/10000000000) (-534990031/2500000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-23707321/625000000) (23707321/625000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-9851154519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4838731727/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2520891983/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-440160747/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2732220139/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1238650921/5000000000) := imul_px (-2732220139/10000000000) (-1238650921/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-349585007/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-450701171/10000000000) := imul_px (-349585007/5000000000) (-450701171/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-845501767/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (137533853/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2191170411/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1486459761/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14r : (457447599872022193/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2292351172937830031/64000000000000000) := imul_nn (457447599872022193/12800000000000000) (2292351172937830031/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4532117/1048576) (4616299/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4467/1024) (42091/1048576) (by norm_num) hx14
  have hc14r : (-3806832877/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3049943687/10000000000) := cos_encl2 _ (4467/1024) (isub (-3806832877/10000000000) (-3049943687/10000000000) (imul_py (-3429769887/10000000000) (-3427006677/10000000000) pt119.1 hd14.1 (by norm_num)) (imul_nx (-37706299/1000000000) (37706299/1000000000) pt119.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9531112813/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9248195437/10000000000) := sin_encl2 _ (4467/1024) (iadd (-9531112813/10000000000) (-9248195437/10000000000) (imul_py (-9393438057/10000000000) (-9385870193/10000000000) pt119.2 hd14.1 (by norm_num)) (imul_nx (-34418689/2500000000) (34418689/2500000000) pt119.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-3806832877/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-3049943687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9531112813/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9248195437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-1017419431/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-23456383/312500000) := imul_px (-1017419431/10000000000) (-23456383/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-127364921/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-284502583/1250000000) := imul_px (-127364921/500000000) (-284502583/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-541684593/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (312367137/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (917521201/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (5156278141/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp123 rp124 h1 h2
  have hx15r : (37552532138671324957/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (73508753310411991/2000000000000000) := imul_nn (37552532138671324957/1024000000000000000) (73508753310411991/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (2755799/524288) (2798889/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (10849/2048) (21545/524288) (by norm_num) hx15
  have hc15r : (2587253607/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5864389593/10000000000) := cos_encl2 _ (10849/2048) (isub (2587253607/5000000000) (5864389593/10000000000) (imul_nn (2758558621/5000000000) (1104355913/2000000000) pt122.1 hd15.1 (by norm_num)) (imul_nx (-85652507/2500000000) (85652507/2500000000) pt122.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-4282086909/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1012914017/1250000000) := sin_encl2 _ (10849/2048) (iadd (-4282086909/5000000000) (-1012914017/1250000000) (imul_py (-8337262767/10000000000) (-8330223187/10000000000) pt122.2 hd15.1 (by norm_num)) (imul_px (-226911051/10000000000) (226911051/10000000000) pt122.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2587253607/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (5864389593/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-4282086909/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1012914017/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (306909451/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1514179741/10000000000) := imul_nn (306909451/2500000000) (1514179741/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-88450457/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1922488829/10000000000) := imul_px (-88450457/400000000) (-1922488829/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-1480785161/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (427782803/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-376219023/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (25263979/78125000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp126 rp127 h1 h2
  have hx16r : (19223743905643011007/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4816679757712614381/128000000000000000) := imul_nn (19223743905643011007/512000000000000000) (4816679757712614381/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 5 (6428123/1048576) (6516261/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (12641/2048) (44069/1048576) (by norm_num) hx16
  have hc16r : (9883397429/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2496283909/2500000000) := cos_encl2 _ (12641/2048) (isub (9883397429/10000000000) (2496283909/2500000000) (imul_nn (9929877849/10000000000) (621165951/625000000) pt125.1 hd16.1 (by norm_num)) (imul_nx (-2324021/500000000) (2324021/500000000) pt125.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (-1523649783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-171819979/2500000000) := sin_encl2 _ (12641/2048) (iadd (-1523649783/10000000000) (-171819979/2500000000) (imul_py (-552976607/5000000000) (-220995297/2000000000) pt125.2 hd16.1 (by norm_num)) (imul_px (-417696569/10000000000) (417696569/10000000000) pt125.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9883397429/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (2496283909/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (-1523649783/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (-171819979/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (566444311/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (24962851/100000000) := imul_nn (566444311/2500000000) (24962851/100000000) hp16 hc16 (by norm_num)
  have hi16 : (-95228157/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (-157559503/10000000000) := imul_px (-95228157/2500000000) (-157559503/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (784992083/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (927039823/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-757131651/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3076229809/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1158799779/5000000000) (-183982519/5000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-10275991881/10000000000) (10437852023/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (566444311/156250000) (24962851/6250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (4731768893/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (40662002327/5000000000) := iadd (4731768893/2000000000) (40662002327/5000000000) (iadd (-12593591439/10000000000) (20691721527/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2126071331/2000000000) (31455076807/5000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-307622981/2000000000) (189282913/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (-95228157/156250000) (-157559503/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (12772742877/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (70542870567/10000000000) := isub (12772742877/10000000000) (70542870567/10000000000) (isub (10251790829/10000000000) (64448268519/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-24962851/200000000) (-1062083083/10000000000) hM hr16 (by norm_num)
  have u2 := imul_px (-646230921/1250000000) (-1066834779/5000000000) hT hi16 (by norm_num)
  have hY := iadd (-3208994959/5000000000) (-3195752641/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3835392217/1250000000) (33880244453/10000000000) hT hr16 (by norm_num)
  have v2 := imul_nx (73856017/10000000000) (95228157/5000000000) hM hi16 (by norm_num)
  have hYI := isub (15246340711/5000000000) (8451597109/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-17/64) (-15/64) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-461180047989/2500000000) (-1836199274063/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (265083313/312500000) hT h2s (by norm_num)
  have g1 := imul_py (-92098950577/2000000000) (-208020926531/5000000000) hw hr16 (by norm_num)
  have g2 := imul_px (-323115461/10000000000) (0) hwi hi16 (by norm_num)
  have hZ := iadd (-230408934173/5000000000) (-208020926531/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (2117515279/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_nx (28931064503/10000000000) (562141773/80000000) hw hi16 (by norm_num)
  have hZI := isub (-562141773/80000000) (-3351693653/1250000000) g3 g4 (by norm_num)
  have hPR2 : (571415693/250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (41183057481/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2248214529/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (27578437977/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (571415693/250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (17/32) (6949/512) (2097153/8388608) (571415693/250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (13867/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (13867/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp128 rp129 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4805935976418542539/512000000000000000) := imul_nn (1198798048776814713/128000000000000000) (4805935976418542539/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3231855/1048576) (3254161/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3167/1024) (11153/1048576) (by norm_num) hx2
  have hc2r : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495582573/2500000000) := cos_encl2 _ (3167/1024) (isub (-9993276299/10000000000) (-2495582573/2500000000) (imul_py (-2497021447/2500000000) (-9987520803/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_px (-5190511/10000000000) (5190511/10000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (594234839/10000000000) := sin_encl2 _ (3167/1024) (iadd (190867043/5000000000) (594234839/10000000000) (imul_nn (24398533/500000000) (97599653/2000000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-53118287/5000000000) (53118287/5000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2495582573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (594234839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6914898397/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-135186227/200000000) := imul_px (-6914898397/10000000000) (-135186227/200000000) hp2 hc2 (by norm_num)
  have hi2 : (51696537/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (205591911/5000000000) := imul_nn (51696537/2000000000) (205591911/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3085101603/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (64813773/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (51696537/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (205591911/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp130 rp131 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15234456606973009133/1024000000000000000) := imul_nn (1900049953249884351/128000000000000000) (15234456606973009133/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2423363/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4699/2048) (17475/1048576) (by norm_num) hx3
  have hc3r : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1623834351/2500000000) := cos_encl2 _ (4699/2048) (isub (-1686509893/2500000000) (-1623834351/2500000000) (imul_py (-103455441/156250000) (-413764297/625000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-31222837/2500000000) (31222837/2500000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802184253/5000000000) := sin_encl2 _ (4699/2048) (iadd (7382638873/10000000000) (3802184253/5000000000) (imul_nn (3746491673/5000000000) (7494024033/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-110344473/10000000000) (110344473/10000000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1623834351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3802184253/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-188169117/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3501232151/10000000000) := imul_px (-188169117/500000000) (-3501232151/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3979521151/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4242214389/10000000000) := imul_nn (3979521151/10000000000) (4242214389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-678280737/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-260543501/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1059500959/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4653398211/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp132 rp133 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961187195283092813/51200000000000000) := imul_nn (2397596097555237861/128000000000000000) (961187195283092813/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6508745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12669/2048) (22217/1048576) (by norm_num) hx4
  have hc4r : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994679589/2000000000) := cos_encl2 _ (12669/2048) (isub (9930060719/10000000000) (1994679589/2000000000) (imul_nn (4975306159/5000000000) (4976423173/5000000000) pt77.1 hd4.1 (by norm_num)) (imul_nx (-20551599/10000000000) (20551599/10000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758877569/10000000000) := sin_encl2 _ (12669/2048) (iadd (-147606597/1250000000) (-758877569/10000000000) (imul_py (-484987017/5000000000) (-969756311/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-105439371/5000000000) (105439371/5000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994679589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-758877569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2276475731/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2387640379/5000000000) := imul_nn (2276475731/5000000000) (2387640379/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-28269721/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-86986697/2500000000) := imul_px (-28269721/500000000) (-86986697/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (154986829/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4514737257/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (459076177/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4305451423/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp134 rp135 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2231807553173600633/102400000000000000) := imul_nn (5567045739106324653/256000000000000000) (2231807553173600633/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1518523/524288) (1544261/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2991/1024) (12869/524288) (by norm_num) hx5
  have hc5r : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303149549/312500000) := cos_encl2 _ (2991/1024) (isub (-122639867/125000000) (-303149549/312500000) (imul_py (-9757457157/10000000000) (-9754517771/10000000000) pt80.1 hd5.1 (by norm_num)) (imul_px (-53732203/10000000000) (53732203/10000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1214286931/5000000000) := sin_encl2 _ (2991/1024) (iadd (974453887/5000000000) (1214286931/5000000000) (imul_nn (1094205547/5000000000) (1094535271/5000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-5987583/250000000) (5987583/250000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-303149549/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1214286931/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-208623861/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-980790163/2500000000) := imul_px (-208623861/500000000) (-980790163/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (197042761/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1032817607/10000000000) := imul_nn (197042761/2500000000) (1032817607/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-59561299/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (118315321/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (223039023/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (533826903/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp136 rp137 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4969265711959556063/204800000000000000) := imul_nn (6197696004056611539/256000000000000000) (4969265711959556063/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5620339/1048576) (5677453/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11033/2048) (28557/1048576) (by norm_num) hx6
  have hc6r : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6460201873/10000000000) := cos_encl2 _ (11033/2048) (isub (3016293193/5000000000) (6460201873/10000000000) (imul_nn (1561308921/2500000000) (249902103/400000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-106324649/5000000000) (106324649/5000000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-954395549/1250000000) := sin_encl2 _ (11033/2048) (iadd (-7978352709/10000000000) (-954395549/1250000000) (imul_py (-3904103189/5000000000) (-7805310723/10000000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-170146331/10000000000) (170146331/10000000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6460201873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-954395549/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2201878267/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2493752911/10000000000) := imul_nn (2201878267/10000000000) (2493752911/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-769946539/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2786815051/10000000000) := imul_px (-769946539/2500000000) (-2786815051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (476017943/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (771332379/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5394509/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2551453979/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp138 rp139 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6745984009240595217/256000000000000000) := imul_nn (6730903205579096961/256000000000000000) (6745984009240595217/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1278277/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (609/512) (31045/1048576) (by norm_num) hx7
  have hc7r : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996475489/10000000000) := cos_encl2 _ (609/512) (isub (3445243737/10000000000) (3996475489/10000000000) (imul_nn (3720044041/10000000000) (744335037/2000000000) pt86.1 hd7.1 (by norm_num)) (imul_px (-17175019/625000000) (17175019/625000000) pt86.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878368547/2000000000) := sin_encl2 _ (609/512) (iadd (4583700411/5000000000) (1878368547/2000000000) (imul_nn (9277587787/10000000000) (928165577/1000000000) pt86.2 hd7.1 (by norm_num)) (imul_px (-22037393/2000000000) (22037393/2000000000) pt86.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3996475489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1878368547/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1153060611/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1421408711/10000000000) := imul_nn (1153060611/10000000000) (1421408711/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (767040709/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3340355049/10000000000) := imul_nn (767040709/2500000000) (3340355049/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3057132383/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4506738227/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (222457857/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1472952257/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp140 rp141 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28835615858486641309/1024000000000000000) := imul_nn (7192788292667318559/256000000000000000) (28835615858486641309/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (777017/262144) (793543/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6135/2048) (8263/262144) (by norm_num) hx8
  have hc8r : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842859741/10000000000) := cos_encl2 _ (6135/2048) (isub (-1987896189/2000000000) (-9842859741/10000000000) (imul_py (-9893627831/10000000000) (-1977742571/2000000000) pt89.1 hd8.1 (by norm_num)) (imul_px (-22926557/5000000000) (22926557/5000000000) pt89.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1766547339/10000000000) := sin_encl2 _ (6135/2048) (iadd (1142113683/10000000000) (1766547339/10000000000) (imul_nn (726984589/5000000000) (363672961/2500000000) pt89.2 hd8.1 (by norm_num)) (imul_nx (-62371099/2000000000) (62371099/2000000000) pt89.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842859741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1766547339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3293042659/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3055856781/10000000000) := imul_px (-3293042659/10000000000) (-3055856781/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (7091711/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (146318399/2500000000) := imul_nn (7091711/200000000) (146318399/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-58977569/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (725440723/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (480374269/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6325276/9765625) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30468913213933718237/1024000000000000000) := imul_nn (1900049953250686839/64000000000000000) (30468913213933718237/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2423363/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4699/1024) (17475/524288) (by norm_num) hx9
  have hc9r : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-900625199/10000000000) := cos_encl2 _ (4699/1024) (isub (-390712223/2500000000) (-900625199/10000000000) (imul_py (-1232079241/10000000000) (-24627897/200000000) pt92.1 hd9.1 (by norm_num)) (imul_nx (-330769651/10000000000) (330769651/10000000000) pt92.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938615011/5000000000) := sin_encl2 _ (4699/1024) (iadd (-1992975023/2000000000) (-4938615011/5000000000) (imul_py (-9923808783/10000000000) (-4959148177/5000000000) pt92.2 hd9.1 (by norm_num)) (imul_nx (-10266583/2500000000) (10266583/2500000000) pt92.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-900625199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938615011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-48638013/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-261687167/10000000000) := imul_px (-48638013/1000000000) (-261687167/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1550603283/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2869944509/10000000000) := imul_px (-1550603283/5000000000) (-2869944509/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-361145203/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1189194279/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (425634031/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (721427623/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp144 rp145 h1 h2
  have hx10r : (796464183666316749/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15964973742280402623/512000000000000000) := imul_nn (796464183666316749/25600000000000000) (15964973742280402623/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1567395/262144) (1585757/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12317/2048) (9181/262144) (by norm_num) hx10
  have hc10r : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946678433/2000000000) := cos_encl2 _ (12317/2048) (isub (9541304699/10000000000) (1946678433/2000000000) (imul_nn (9634392251/10000000000) (9640304613/10000000000) pt95.1 hd10.1 (by norm_num)) (imul_nx (-1454493/156250000) (1454493/156250000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1159328929/5000000000) := sin_encl2 _ (12317/2048) (iadd (-299554763/1000000000) (-1159328929/5000000000) (imul_py (-265791779/1000000000) (-1328143849/5000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-4220373/125000000) (4220373/125000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1946678433/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1159328929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (653202009/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (716068239/2500000000) := imul_nn (653202009/2500000000) (716068239/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-881508309/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-634945437/10000000000) := imul_px (-881508309/10000000000) (-634945437/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (189051763/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (810693447/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (164205563/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1486096339/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp146 rp147 h1 h2
  have hx11r : (4147159874303162103/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33251613747907380021/1024000000000000000) := imul_nn (4147159874303162103/128000000000000000) (33251613747907380021/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1031463/1048576) (1107673/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2089/2048) (38105/1048576) (by norm_num) hx11
  have hc11r : (4920379741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5543150809/10000000000) := cos_encl2 _ (2089/2048) (isub (4920379741/10000000000) (5543150809/10000000000) (imul_nn (1046007493/2000000000) (1046698617/2000000000) pt98.1 hd11.1 (by norm_num)) (imul_px (-77414431/2500000000) (77414431/2500000000) pt98.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (8325372111/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (108892079/125000000) := sin_encl2 _ (2089/2048) (iadd (8325372111/10000000000) (108892079/125000000) (imul_nn (8515555993/10000000000) (4260591219/5000000000) pt98.2 hd11.1 (by norm_num)) (imul_px (-95091941/5000000000) (95091941/5000000000) pt98.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (4920379741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (5543150809/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (8325372111/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (108892079/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1277070949/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1550661689/10000000000) := imul_nn (1277070949/10000000000) (1550661689/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2160827299/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2436950117/10000000000) := imul_nn (2160827299/10000000000) (2436950117/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (3167588579/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1401032231/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1490927557/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1081828559/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp148 rp149 h1 h2
  have hx12r : (8595292101613450917/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34458200512622579231/1024000000000000000) := imul_nn (8595292101613450917/256000000000000000) (34458200512622579231/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1132163/524288) (1171837/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1125/512) (19837/524288) (by norm_num) hx12
  have hc12r : (-6169392889/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1110434861/2000000000) := cos_encl2 _ (1125/512) (isub (-6169392889/10000000000) (-1110434861/2000000000) (imul_py (-5862881877/10000000000) (-5858685317/10000000000) pt101.1 hd12.1 (by norm_num)) (imul_px (-76627753/2500000000) (76627753/2500000000) pt101.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1574679719/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8322854059/10000000000) := sin_encl2 _ (1125/512) (iadd (1574679719/2000000000) (8322854059/10000000000) (imul_nn (8095227033/10000000000) (8101025621/10000000000) pt101.2 hd12.1 (by norm_num)) (imul_nx (-110914219/5000000000) (110914219/5000000000) pt101.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-6169392889/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1110434861/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1574679719/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (8322854059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-41197193/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-343054727/2500000000) := imul_px (-41197193/250000000) (-343054727/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (389181817/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1111546083/5000000000) := imul_nn (389181817/2000000000) (1111546083/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1519700859/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (33061797/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4927764199/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7632234961/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-99185391/500000000) (-5318953/80000000) hM hS12 (by norm_num)
  have e2 := imul_nn (66582563923/10000000000) (12919458277/1250000000) hT hI12 (by norm_num)
  have e3 := icmul (-123591579/62500000) (-1029164181/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (44824203463/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (17244834039/2000000000) := iadd (44824203463/10000000000) (17244834039/2000000000) (iadd (64598856103/10000000000) (102690797091/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2053377059/1000000000) (458467939/80000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1788805069/5000000000) (-2155896837/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1167545451/500000000) (3334638249/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-797487713/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (37535193493/10000000000) := isub (-797487713/2000000000) (37535193493/10000000000) (isub (22689667427/10000000000) (60886102513/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (150086443/2500000000) (772447369/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (26292576269/10000000000) (6021019349/2000000000) hT hi12 (by norm_num)
  have hY := iadd (26892922041/10000000000) (15438772057/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22315682631/10000000000) (-4635258987/2500000000) hT hr12 (by norm_num)
  have v2 := imul_py (-1042074453/10000000000) (-106416903/1250000000) hM hi12 (by norm_num)
  have hYI := isub (-21464347407/10000000000) (-3499792299/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-135/512) (-119/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-918246121407/5000000000) (-1827989654541/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4222412109/5000000000) (3385498047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (125420098379/5000000000) (302633301481/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (3209543/19531250) (1881568547/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (126241741387/5000000000) (12255857543/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2789460329/10000000000) (-579407373/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-25516821987/625000000) (-71142033521/2000000000) hw hi12 (by norm_num)
  have hZI := isub (88230176819/2500000000) (203555168523/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1245551557/400000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (74905462221/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3606440213/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (12773630579/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1245551557/400000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3606440213/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (9/16) (13867/1024) (4481311/16777216) (1245551557/400000000) (3606440213/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_G4x_c14
end EM

#print axioms EM.RB2_G4x_c14.tile0
#print axioms EM.RB2_G4x_c14.tile1
#print axioms EM.RB2_G4x_c14.tile2
#print axioms EM.RB2_G4x_c14.tile3
#print axioms EM.RB2_G4x_c14.tile4
#print axioms EM.RB2_G4x_c14.tile5
