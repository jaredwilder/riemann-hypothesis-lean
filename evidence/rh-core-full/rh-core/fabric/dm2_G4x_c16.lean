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
namespace RB2_G4x_c16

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

theorem pt0 : ((-1999799241/2000000000) ≤ Real.cos (6463/2048) ∧ Real.cos (6463/2048) ≤ (-2499749051/2500000000)) ∧ ((-141685911/10000000000) ≤ Real.sin (6463/2048) ∧ Real.sin (6463/2048) ≤ (-14168591/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9995990067/10000000000) ≤ Real.cos (29/1024) ∧ Real.cos (29/1024) ≤ (2498997517/2500000000)) ∧ ((283165269/10000000000) ≤ Real.sin (29/1024) ∧ Real.sin (29/1024) ≤ (28316527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2493119283/2500000000) ≤ Real.cos (3141/1024) ∧ Real.cos (3141/1024) ≤ (-9972477131/10000000000)) ∧ ((741417463/10000000000) ≤ Real.sin (3141/1024) ∧ Real.sin (3141/1024) ≤ (92677183/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((507903033/2500000000) ≤ Real.cos (1399/1024) ∧ Real.cos (1399/1024) ≤ (2031612133/10000000000)) ∧ ((4895726507/5000000000) ≤ Real.sin (1399/1024) ∧ Real.sin (1399/1024) ≤ (1958290603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((653765733/2000000000) ≤ Real.cos (2535/2048) ∧ Real.cos (2535/2048) ≤ (1634414333/5000000000)) ∧ ((945064861/1000000000) ≤ Real.sin (2535/2048) ∧ Real.sin (2535/2048) ≤ (9450648611/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1505270477/2000000000) ≤ Real.cos (2481/1024) ∧ Real.cos (2481/1024) ≤ (-14699907/19531250)) ∧ ((6584376947/10000000000) ≤ Real.sin (2481/1024) ∧ Real.sin (2481/1024) ≤ (1646094237/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp33 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp34 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-2497021447/2500000000) ≤ Real.cos (3167/1024) ∧ Real.cos (3167/1024) ≤ (-9988085787/10000000000)) ∧ ((60999783/1250000000) ≤ Real.sin (3167/1024) ∧ Real.sin (3167/1024) ≤ (97599653/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-103455441/156250000) ≤ Real.cos (4699/2048) ∧ Real.cos (4699/2048) ≤ (-6621148223/10000000000)) ∧ ((234188251/312500000) ≤ Real.sin (4699/2048) ∧ Real.sin (4699/2048) ≤ (7494024033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((1990569269/2000000000) ≤ Real.cos (12669/2048) ∧ Real.cos (12669/2048) ≤ (4976423173/5000000000)) ∧ ((-484987017/5000000000) ≤ Real.sin (12669/2048) ∧ Real.sin (12669/2048) ≤ (-969974033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((-9757457157/10000000000) ≤ Real.cos (2991/1024) ∧ Real.cos (2991/1024) ≤ (-2439364289/2500000000)) ∧ ((2189070541/10000000000) ≤ Real.sin (2991/1024) ∧ Real.sin (2991/1024) ≤ (1094535271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((3123776287/5000000000) ≤ Real.cos (11033/2048) ∧ Real.cos (11033/2048) ≤ (249902103/400000000)) ∧ ((-3904103189/5000000000) ≤ Real.sin (11033/2048) ∧ Real.sin (11033/2048) ≤ (-7808206377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((232604699/625000000) ≤ Real.cos (609/512) ∧ Real.cos (609/512) ≤ (744335037/2000000000)) ∧ ((9281655769/10000000000) ≤ Real.sin (609/512) ∧ Real.sin (609/512) ≤ (928165577/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-9893627831/10000000000) ≤ Real.cos (6135/2048) ∧ Real.cos (6135/2048) ≤ (-989362783/1000000000)) ∧ ((1454691843/10000000000) ≤ Real.sin (6135/2048) ∧ Real.sin (6135/2048) ≤ (363672961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-1232079241/10000000000) ≤ Real.cos (4699/1024) ∧ Real.cos (4699/1024) ≤ (-30801981/250000000)) ∧ ((-9923808783/10000000000) ≤ Real.sin (4699/1024) ∧ Real.sin (4699/1024) ≤ (-4961904391/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((2410076153/2500000000) ≤ Real.cos (12317/2048) ∧ Real.cos (12317/2048) ≤ (9640304613/10000000000)) ∧ ((-265791779/1000000000) ≤ Real.sin (12317/2048) ∧ Real.sin (12317/2048) ≤ (-2657917789/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-499806481/500000000) ≤ Real.cos (6377/2048) ∧ Real.cos (6377/2048) ≤ (-9996129619/10000000000)) ∧ ((278195327/10000000000) ≤ Real.sin (6377/2048) ∧ Real.sin (6377/2048) ≤ (2173401/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-2197209/3200000) ≤ Real.cos (4767/2048) ∧ Real.cos (4767/2048) ≤ (-1716569531/2500000000)) ∧ ((7270091107/10000000000) ≤ Real.sin (4767/2048) ∧ Real.sin (4767/2048) ≤ (1817522777/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((9984791851/10000000000) ≤ Real.cos (12755/2048) ∧ Real.cos (12755/2048) ≤ (2496197963/2500000000)) ∧ ((-55129999/1000000000) ≤ Real.sin (12755/2048) ∧ Real.sin (12755/2048) ≤ (-551299989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-4926336707/5000000000) ≤ Real.cos (3041/1024) ∧ Real.cos (3041/1024) ≤ (-9852673413/10000000000)) ∧ ((1710212443/10000000000) ≤ Real.sin (3041/1024) ∧ Real.sin (3041/1024) ≤ (427553111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((266454803/400000000) ≤ Real.cos (1393/256) ∧ Real.cos (1393/256) ≤ (1665342519/2500000000)) ∧ ((-1491658791/2000000000) ≤ Real.sin (1393/256) ∧ Real.sin (1393/256) ≤ (-3729146977/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((3171752453/10000000000) ≤ Real.cos (639/512) ∧ Real.cos (639/512) ≤ (1585876227/5000000000)) ∧ ((9483669457/10000000000) ≤ Real.sin (639/512) ∧ Real.sin (639/512) ≤ (4741834729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-9965575679/10000000000) ≤ Real.cos (783/256) ∧ Real.cos (783/256) ≤ (-4982787839/5000000000)) ∧ ((829036423/10000000000) ≤ Real.sin (783/256) ∧ Real.sin (783/256) ≤ (103629553/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-35677809/625000000) ≤ Real.cos (4767/1024) ∧ Real.cos (4767/1024) ≤ (-570844943/10000000000)) ∧ ((-2495923377/2500000000) ≤ Real.sin (4767/1024) ∧ Real.sin (4767/1024) ≤ (-9983693507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((4900641371/5000000000) ≤ Real.cos (12459/2048) ∧ Real.cos (12459/2048) ≤ (9801282743/10000000000)) ∧ ((-1983647297/10000000000) ≤ Real.sin (12459/2048) ∧ Real.sin (12459/2048) ≤ (-30994489/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((4600245869/10000000000) ≤ Real.cos (1119/1024) ∧ Real.cos (1119/1024) ≤ (460024587/1000000000)) ∧ ((8879061771/10000000000) ≤ Real.sin (1119/1024) ∧ Real.sin (1119/1024) ≤ (2219765443/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (13929/1024) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13929/1024) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4827423539003253003/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (4827423539003253003/512000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3297941/1048576) (3320171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (11115/1048576) (by norm_num) hx2
  have hc2r : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998466283/5000000000) := cos_encl2 _ (6463/2048) (isub (-10000498089/10000000000) (-4998466283/5000000000) (imul_py (-1999799241/2000000000) (-199968689/200000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-375471/2500000000) (375471/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35687689/10000000000) := sin_encl2 _ (6463/2048) (iadd (-247676171/10000000000) (-35687689/10000000000) (imul_py (-141685911/10000000000) (-141677949/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5299513/500000000) (5299513/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998466283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-35687689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6919895551/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6842910857/10000000000) := imul_px (-6919895551/10000000000) (-6842910857/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-42845197/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1221413/500000000) := imul_px (-42845197/2500000000) (-1221413/500000000) hp2 hs2 (by norm_num)
  have hS2 : (3080104449/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3157089143/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-42845197/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1221413/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7651285284422561181/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (7651285284422561181/512000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2492757/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (17579/1048576) (by norm_num) hx3
  have hc3r : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3609282531/5000000000) := cos_encl2 _ (4903/2048) (isub (-1489508477/2000000000) (-3609282531/5000000000) (imul_py (-1466713801/2000000000) (-3666269221/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5698669/500000000) (5698669/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6921383123/10000000000) := sin_encl2 _ (4903/2048) (iadd (3337269229/5000000000) (6921383123/10000000000) (imul_nn (6797483109/10000000000) (849804809/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-122944651/10000000000) (122944651/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3609282531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6921383123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1038681629/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1979224641/5000000000) := imul_px (-1038681629/2500000000) (-1979224641/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (732024211/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (60331257/156250000) := imul_nn (732024211/2000000000) (60331257/156250000) hp3 hs3 (by norm_num)
  have hS3 : (-1074622067/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-801360139/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3488740267/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (959193047/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9654847078012982991/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (9654847078012982991/512000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3723/524288) (25973/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (11125/524288) (by norm_num) hx4
  have hc4r : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (312562457/312500000) := cos_encl2 _ (29/1024) (isub (998773113/1000000000) (312562457/312500000) (imul_nn (4996869843/5000000000) (2498997517/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1502139/2500000000) (1502139/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (247636359/5000000000) := sin_encl2 _ (29/1024) (iadd (8874259/1250000000) (247636359/5000000000) (imul_nn (3538769/125000000) (28316527/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-26513431/1250000000) (26513431/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (312562457/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (247636359/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (935933787/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2394487407/5000000000) := imul_nn (935933787/2000000000) (2394487407/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (16631843/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (237137463/10000000000) := imul_nn (16631843/5000000000) (237137463/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (901261717/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (159504587/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3522003953/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4073909651/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22417860682281583143/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (22417860682281583143/1024000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3190695/1048576) (3242073/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (25689/1048576) (by norm_num) hx5
  have hc5r : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975660229/5000000000) := cos_encl2 _ (3141/1024) (isub (-4995320537/5000000000) (-4975660229/5000000000) (imul_py (-2493119283/2500000000) (-24923711/25000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9081971/5000000000) (9081971/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (985732579/10000000000) := sin_encl2 _ (3141/1024) (iadd (496879849/10000000000) (985732579/10000000000) (imul_nn (185298741/2500000000) (92677183/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48863023/2000000000) (48863023/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4975660229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (985732579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-212439699/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-515871261/1250000000) := imul_px (-212439699/500000000) (-515871261/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (206063937/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (419209801/10000000000) := imul_nn (206063937/10000000000) (419209801/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-80468389/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-139355413/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (372806789/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1123279863/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (24957417646864568409/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (24957417646864568409/1024000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2895349/524288) (2924043/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (14347/524288) (by norm_num) hx6
  have hc6r : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522466511/2000000000) := cos_encl2 _ (5683/1024) (isub (7243200179/10000000000) (1522466511/2000000000) (imul_nn (297055023/400000000) (7429157159/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-45793849/2500000000) (45793849/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1622011637/2500000000) := sin_encl2 _ (5683/1024) (iadd (-3448573297/5000000000) (-1622011637/2500000000) (imul_py (-1673462427/2500000000) (-3345671717/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-101648443/5000000000) (101648443/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1522466511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1622011637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (543761973/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1469247931/5000000000) := imul_nn (543761973/2000000000) (1469247931/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2662421351/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-608838791/2500000000) := imul_px (-2662421351/10000000000) (-608838791/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2075062753/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2799140449/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1065646539/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (32152567/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27104582466178445091/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (27104582466178445091/1024000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (350375/262144) (365913/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (7769/262144) (by norm_num) hx7
  have hc7r : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1160897693/5000000000) := cos_encl2 _ (1399/1024) (isub (1740536681/10000000000) (1160897693/5000000000) (imul_nn (1015359967/5000000000) (2031612133/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-290183253/10000000000) (290183253/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9851662651/10000000000) := sin_encl2 _ (1399/1024) (iadd (4863471693/5000000000) (9851662651/10000000000) (imul_nn (4893576511/5000000000) (1958290603/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-15052409/2500000000) (15052409/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1160897693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9851662651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (75063711/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (825782667/10000000000) := imul_nn (75063711/1250000000) (825782667/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (838983143/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3503897159/10000000000) := imul_nn (838983143/2500000000) (3503897159/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2675572441/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (906230779/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4421579111/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5561661447/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (28964541234045412029/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (28964541234045412029/1024000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1653049/524288) (1686215/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (16583/524288) (by norm_num) hx8
  have hc8r : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994435807/2000000000) := cos_encl2 _ (3261/1024) (isub (-312636109/312500000) (-1994435807/2000000000) (imul_py (-4995383013/5000000000) (-9985768497/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6794731/5000000000) (6794731/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113425823/10000000000) := sin_encl2 _ (3261/1024) (iadd (-149129571/2000000000) (-113425823/10000000000) (imul_py (-429644297/10000000000) (-429429381/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-158001779/5000000000) (158001779/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1994435807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-113425823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-16572681/50000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3198250681/10000000000) := imul_px (-16572681/50000000) (-3198250681/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-247040083/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-36377627/10000000000) := imul_px (-247040083/10000000000) (-36377627/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-638963759/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (85334487/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1043634757/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (276264191/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7651285284425792709/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (7651285284425792709/256000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (623259/131072) (632037/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (4389/131072) (by norm_num) hx9
  have hc9r : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094998427/10000000000) := cos_encl2 _ (9807/2048) (isub (1333769/31250000) (1094998427/10000000000) (imul_nn (380344449/5000000000) (761115609/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-166941409/5000000000) (166941409/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2484979177/2500000000) := sin_encl2 _ (9807/2048) (iadd (-9996479353/10000000000) (-2484979177/2500000000) (imul_py (-4985496541/5000000000) (-9965402979/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-25486271/10000000000) (25486271/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094998427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2484979177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (64172509/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (340778613/10000000000) := imul_nn (64172509/5000000000) (340778613/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-9722007/31250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2989036131/10000000000) := imul_px (-9722007/31250000) (-2989036131/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-510618741/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (95931381/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (265874197/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2536247689/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3207270776030102919/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (401801098727616681/12800000000000000) := imul_nn (3207270776030102919/102400000000000000) (401801098727616681/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1622215/262144) (1640505/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (9145/262144) (by norm_num) hx10
  have hc10r : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500728457/2500000000) := cos_encl2 _ (12745/2048) (isub (9954974059/10000000000) (2500728457/2500000000) (imul_nn (4987953473/5000000000) (9981980941/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-20932887/10000000000) (20932887/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251456499/10000000000) := sin_encl2 _ (12745/2048) (iadd (-948272553/10000000000) (-251456499/10000000000) (imul_py (-60004709/1000000000) (-299840981/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-348225463/10000000000) (348225463/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2500728457/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-251456499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2825952719/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2943585861/10000000000) := imul_nn (2825952719/10000000000) (2943585861/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-139525429/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-71381821/10000000000) := imul_px (-139525429/5000000000) (-71381821/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1157666989/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3711036909/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (78444593/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (616216467/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16700141627397729093/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (836865450206942787/25600000000000000) := imul_nn (16700141627397729093/512000000000000000) (836865450206942787/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (629905/524288) (668015/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (19055/524288) (by norm_num) hx11
  have hc11r : (2923190361/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3612308031/10000000000) := cos_encl2 _ (2535/2048) (isub (2923190361/10000000000) (3612308031/10000000000) (imul_nn (1633334863/5000000000) (1634414333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-68695873/2000000000) (68695873/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1165700347/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9569452647/10000000000) := sin_encl2 _ (2535/2048) (iadd (1165700347/1250000000) (9569452647/10000000000) (imul_nn (2361101703/2500000000) (9450648611/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-29701009/2500000000) (29701009/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2923190361/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (3612308031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1165700347/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9569452647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (393835807/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1010520527/10000000000) := imul_nn (393835807/5000000000) (1010520527/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2512841003/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (669248597/2500000000) := imul_nn (2512841003/10000000000) (669248597/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (387875699/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1180389359/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3297286933/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (160683133/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (34612264724884000527/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (867232420776323657/25600000000000000) := imul_nn (34612264724884000527/1024000000000000000) (867232420776323657/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (312621/131072) (322515/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (4947/131072) (by norm_num) hx12
  have hc12r : (-1943715997/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272480117/10000000000) := cos_encl2 _ (2481/1024) (isub (-1943715997/2500000000) (-7272480117/10000000000) (imul_py (-1505270477/2000000000) (-188024793/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-248511603/10000000000) (248511603/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (6295622989/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6868441167/10000000000) := sin_encl2 _ (2481/1024) (iadd (6295622989/10000000000) (6868441167/10000000000) (imul_nn (822460901/1250000000) (1646094237/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-284064219/10000000000) (284064219/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1943715997/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7272480117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (6295622989/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (6868441167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2076720209/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-934275607/5000000000) := imul_px (-2076720209/10000000000) (-934275607/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1617562893/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (917304187/5000000000) := imul_nn (1617562893/10000000000) (917304187/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (1026285383/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1426503111/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2457424913/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (697646863/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1337346667/10000000000) (-116258891/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (8356804593/1250000000) (19021777749/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6230160627/2500000000) (-2802826821/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (40596447569/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (72221238613/10000000000) := iadd (40596447569/10000000000) (72221238613/10000000000) (iadd (65517090077/10000000000) (94643853181/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13960087011/10000000000) (19447249443/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3270219671/10000000000) (-2227041327/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (4852688679/2500000000) (2751912561/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-116563443/200000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (22753963841/10000000000) := isub (-116563443/200000000) (22753963841/10000000000) (isub (8093564169/5000000000) (42164718557/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (211671817/2500000000) (486731299/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (11001481219/5000000000) (12505435987/5000000000) hT hi12 (by norm_num)
  have hY := iadd (11424824853/5000000000) (6496083643/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1132461489/400000000) (-12708520439/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-214993169/2500000000) (-146591637/2000000000) hM hi12 (by norm_num)
  have hYI := isub (-172366119/62500000) (-12278534101/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-372219848633/2000000000) (-185269791603/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4250793457/5000000000) (12780761719/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (346186094017/10000000000) (96624560231/2500000000) hw hr12 (by norm_num)
  have g2 := imul_nn (5371817/39062500) (73274039/312500000) hwi hi12 (by norm_num)
  have hZ := iadd (347561279169/10000000000) (97210752543/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-530841323/2000000000) (-794282527/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-85359706409/2500000000) (-29968554009/1000000000) hw hi12 (by norm_num)
  have hZI := isub (11881253339/400000000) (169925130291/5000000000) g3 g4 (by norm_num)
  have hPR2 : (30017900277/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (31748356221/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1064134943/1250000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (4862915577/1250000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30017900277/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1064134943/1250000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (17/32) (35/64) (1745/128) (4481311/16777216) (30017900277/10000000000) (1064134943/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (13929/1024) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13929/1024) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp33 rp34 h1 h2
  have hx2r : (4827423539003253003/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (4827423539003253003/512000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3297941/1048576) (3320171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (11115/1048576) (by norm_num) hx2
  have hc2r : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998466283/5000000000) := cos_encl2 _ (6463/2048) (isub (-10000498089/10000000000) (-4998466283/5000000000) (imul_py (-1999799241/2000000000) (-199968689/200000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-375471/2500000000) (375471/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35687689/10000000000) := sin_encl2 _ (6463/2048) (iadd (-247676171/10000000000) (-35687689/10000000000) (imul_py (-141685911/10000000000) (-141677949/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5299513/500000000) (5299513/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998466283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-35687689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3422677221/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-846149869/1250000000) := imul_px (-3422677221/5000000000) (-846149869/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-84767337/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-24165119/10000000000) := imul_px (-84767337/5000000000) (-24165119/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1577322779/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (403850131/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-84767337/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-24165119/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp35 rp36 h1 h2
  have hx3r : (7651285284422561181/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (7651285284422561181/512000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2492757/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (17579/1048576) (by norm_num) hx3
  have hc3r : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3609282531/5000000000) := cos_encl2 _ (4903/2048) (isub (-1489508477/2000000000) (-3609282531/5000000000) (imul_py (-1466713801/2000000000) (-3666269221/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5698669/500000000) (5698669/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6921383123/10000000000) := sin_encl2 _ (4903/2048) (iadd (3337269229/5000000000) (6921383123/10000000000) (imul_nn (6797483109/10000000000) (849804809/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-122944651/10000000000) (122944651/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3609282531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6921383123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1021003987/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-389107917/1000000000) := imul_px (-1021003987/2500000000) (-389107917/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (1798914143/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (379548549/1000000000) := imul_nn (1798914143/5000000000) (379548549/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-92937039/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-330139061/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (857073403/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3771320371/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9654847078012982991/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (9654847078012982991/512000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3723/524288) (25973/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (11125/524288) (by norm_num) hx4
  have hc4r : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (312562457/312500000) := cos_encl2 _ (29/1024) (isub (998773113/1000000000) (312562457/312500000) (imul_nn (4996869843/5000000000) (2498997517/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1502139/2500000000) (1502139/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (247636359/5000000000) := sin_encl2 _ (29/1024) (iadd (8874259/1250000000) (247636359/5000000000) (imul_nn (3538769/125000000) (28316527/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-26513431/1250000000) (26513431/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (312562457/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (247636359/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2289696727/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2343178417/5000000000) := imul_nn (2289696727/5000000000) (2343178417/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (6510183/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (23205609/1000000000) := imul_nn (6510183/2000000000) (23205609/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (456252883/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (503259839/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3460844527/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4003376461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp39 rp40 h1 h2
  have hx5r : (22417860682281583143/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (22417860682281583143/1024000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3190695/1048576) (3242073/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (25689/1048576) (by norm_num) hx5
  have hc5r : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975660229/5000000000) := cos_encl2 _ (3141/1024) (isub (-4995320537/5000000000) (-4975660229/5000000000) (imul_py (-2493119283/2500000000) (-24923711/25000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-9081971/5000000000) (9081971/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (985732579/10000000000) := sin_encl2 _ (3141/1024) (iadd (496879849/10000000000) (985732579/10000000000) (imul_nn (185298741/2500000000) (92677183/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-48863023/2000000000) (48863023/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4975660229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (985732579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1035819987/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-402448117/1000000000) := imul_px (-1035819987/2500000000) (-402448117/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (100473279/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (81759839/2000000000) := imul_nn (100473279/5000000000) (81759839/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-123314221/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (798771/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (732358217/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (551521957/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp41 rp42 h1 h2
  have hx6r : (24957417646864568409/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (24957417646864568409/1024000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2895349/524288) (2924043/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (14347/524288) (by norm_num) hx6
  have hc6r : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522466511/2000000000) := cos_encl2 _ (5683/1024) (isub (7243200179/10000000000) (1522466511/2000000000) (imul_nn (297055023/400000000) (7429157159/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-45793849/2500000000) (45793849/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1622011637/2500000000) := sin_encl2 _ (5683/1024) (iadd (-3448573297/5000000000) (-1622011637/2500000000) (imul_py (-1673462427/2500000000) (-3345671717/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-101648443/5000000000) (101648443/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1522466511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1622011637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1321874569/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2857369777/10000000000) := imul_nn (1321874569/5000000000) (2857369777/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-129445857/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-592030009/2500000000) := imul_px (-129445857/500000000) (-592030009/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1075246127/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2858967319/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (214574789/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (102202781/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (27104582466178445091/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (27104582466178445091/1024000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (350375/262144) (365913/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (7769/262144) (by norm_num) hx7
  have hc7r : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1160897693/5000000000) := cos_encl2 _ (1399/1024) (isub (1740536681/10000000000) (1160897693/5000000000) (imul_nn (1015359967/5000000000) (2031612133/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-290183253/10000000000) (290183253/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9851662651/10000000000) := sin_encl2 _ (1399/1024) (iadd (4863471693/5000000000) (9851662651/10000000000) (imul_nn (4893576511/5000000000) (1958290603/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-15052409/2500000000) (15052409/2500000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1160897693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9851662651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (145631517/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (801052827/10000000000) := imul_nn (145631517/2500000000) (801052827/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3255431587/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3398965413/10000000000) := imul_nn (3255431587/10000000000) (3398965413/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1366509161/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1830010073/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1082076383/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5443021033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp45 rp46 h1 h2
  have hx8r : (28964541234045412029/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (28964541234045412029/1024000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1653049/524288) (1686215/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (16583/524288) (by norm_num) hx8
  have hc8r : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994435807/2000000000) := cos_encl2 _ (3261/1024) (isub (-312636109/312500000) (-1994435807/2000000000) (imul_py (-4995383013/5000000000) (-9985768497/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-6794731/5000000000) (6794731/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113425823/10000000000) := sin_encl2 _ (3261/1024) (iadd (-149129571/2000000000) (-113425823/10000000000) (imul_py (-429644297/10000000000) (-429429381/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-158001779/5000000000) (158001779/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1994435807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-113425823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-320857321/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-193500363/625000000) := imul_px (-320857321/1000000000) (-193500363/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-47828483/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-35214671/10000000000) := imul_px (-47828483/2000000000) (-35214671/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-59444361/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (282007169/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4089163117/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2703903181/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp47 rp48 h1 h2
  have hx9r : (7651285284425792709/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (7651285284425792709/256000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (623259/131072) (632037/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (4389/131072) (by norm_num) hx9
  have hc9r : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094998427/10000000000) := cos_encl2 _ (9807/2048) (isub (1333769/31250000) (1094998427/10000000000) (imul_nn (380344449/5000000000) (761115609/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-166941409/5000000000) (166941409/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2484979177/2500000000) := sin_encl2 _ (9807/2048) (iadd (-9996479353/10000000000) (-2484979177/2500000000) (imul_py (-4985496541/5000000000) (-9965402979/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-25486271/10000000000) (25486271/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094998427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2484979177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (124013489/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (8231943/250000000) := imul_nn (124013489/10000000000) (8231943/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-601209617/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1444079429/5000000000) := imul_px (-601209617/2000000000) (-1444079429/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-351541399/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (446646029/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (135389379/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (157477969/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp49 rp50 h1 h2
  have hx10r : (3207270776030102919/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (401801098727616681/12800000000000000) := imul_nn (3207270776030102919/102400000000000000) (401801098727616681/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1622215/262144) (1640505/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (9145/262144) (by norm_num) hx10
  have hc10r : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500728457/2500000000) := cos_encl2 _ (12745/2048) (isub (9954974059/10000000000) (2500728457/2500000000) (imul_nn (4987953473/5000000000) (9981980941/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-20932887/10000000000) (20932887/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251456499/10000000000) := sin_encl2 _ (12745/2048) (iadd (-948272553/10000000000) (-251456499/10000000000) (imul_py (-60004709/1000000000) (-299840981/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-348225463/10000000000) (348225463/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2500728457/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-251456499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1363043999/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (177472783/625000000) := imul_nn (1363043999/5000000000) (177472783/625000000) hp10 hc10 (by norm_num)
  have hi10 : (-134594837/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-68859299/10000000000) := imul_px (-134594837/5000000000) (-68859299/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2374546599/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1866428293/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (406962679/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (490157641/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp51 rp52 h1 h2
  have hx11r : (16700141627397729093/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (836865450206942787/25600000000000000) := imul_nn (16700141627397729093/512000000000000000) (836865450206942787/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (629905/524288) (668015/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2535/2048) (19055/524288) (by norm_num) hx11
  have hc11r : (2923190361/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3612308031/10000000000) := cos_encl2 _ (2535/2048) (isub (2923190361/10000000000) (3612308031/10000000000) (imul_nn (1633334863/5000000000) (1634414333/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-68695873/2000000000) (68695873/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1165700347/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9569452647/10000000000) := sin_encl2 _ (2535/2048) (iadd (1165700347/1250000000) (9569452647/10000000000) (imul_nn (2361101703/2500000000) (9450648611/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-29701009/2500000000) (29701009/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2923190361/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (3612308031/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1165700347/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9569452647/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (758705971/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (194671937/2000000000) := imul_nn (758705971/10000000000) (194671937/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2420434401/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2578550703/10000000000) := imul_nn (2420434401/10000000000) (2578550703/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (313325257/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4706216271/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3234359759/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1257334727/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp53 rp54 h1 h2
  have hx12r : (34612264724884000527/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (867232420776323657/25600000000000000) := imul_nn (34612264724884000527/1024000000000000000) (867232420776323657/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (312621/131072) (322515/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (2481/1024) (4947/131072) (by norm_num) hx12
  have hc12r : (-1943715997/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272480117/10000000000) := cos_encl2 _ (2481/1024) (isub (-1943715997/2500000000) (-7272480117/10000000000) (imul_py (-1505270477/2000000000) (-188024793/250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-248511603/10000000000) (248511603/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (6295622989/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (6868441167/10000000000) := sin_encl2 _ (2481/1024) (iadd (6295622989/10000000000) (6868441167/10000000000) (imul_nn (822460901/1250000000) (1646094237/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-284064219/10000000000) (284064219/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1943715997/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7272480117/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (6295622989/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (6868441167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-499408323/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-449348047/2500000000) := imul_px (-499408323/2500000000) (-449348047/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (38899053/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (882370853/5000000000) := imul_nn (38899053/250000000) (882370853/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (567809639/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2908824083/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4790321879/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3397040307/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1318060913/10000000000) (-248416717/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (65160540481/10000000000) (92622427121/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-1498224969/625000000) (-1348044141/625000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (622982501/156250000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (70556887431/10000000000) := iadd (622982501/156250000) (70556887431/10000000000) (iadd (3990154973/625000000) (92125593687/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15447305589/10000000000) (991386333/250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-3078567779/10000000000) (-1047882911/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (116697159/62500000) (2647112559/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-3633829061/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (24062475659/10000000000) := isub (-3633829061/10000000000) (24062475659/10000000000) (isub (17543071411/10000000000) (42734021099/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (393179541/5000000000) (452588793/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (21165035517/10000000000) (24058392789/10000000000) hT hi12 (by norm_num)
  have hY := iadd (21951394599/10000000000) (199708563/80000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13616680057/5000000000) (-24449097447/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-399824293/5000000000) (-680733427/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-26552626687/10000000000) (-23649448861/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1861084594727/10000000000) (-1852683267593/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12752380371/10000000000) (1745/1024) hT h2s (by norm_num)
  have g1 := imul_nx (104062451/3125000) (185888227283/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1984222079/10000000000) (3007299099/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (334984065279/10000000000) (74956750733/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-680834003/2000000000) (-458420577/2000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-328433360271/10000000000) (-288270498473/10000000000) hw hi12 (by norm_num)
  have hZI := isub (142433164229/5000000000) (163070628693/5000000000) g3 g4 (by norm_num)
  have hPR2 : (29715373107/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (62183855089/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10169133761/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (19801829423/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29715373107/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10169133761/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (35/64) (9/16) (1745/128) (4310651/16777216) (29715373107/10000000000) (10169133761/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (13867/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (13867/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4805935976418542539/512000000000000000) := imul_nn (1198798048776814713/128000000000000000) (4805935976418542539/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3231855/1048576) (3254161/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3167/1024) (11153/1048576) (by norm_num) hx2
  have hc2r : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495582573/2500000000) := cos_encl2 _ (3167/1024) (isub (-9993276299/10000000000) (-2495582573/2500000000) (imul_py (-2497021447/2500000000) (-9987520803/10000000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-5190511/10000000000) (5190511/10000000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (594234839/10000000000) := sin_encl2 _ (3167/1024) (iadd (190867043/5000000000) (594234839/10000000000) (imul_nn (24398533/500000000) (97599653/2000000000) pt55.2 hd2.1 (by norm_num)) (imul_nx (-53118287/5000000000) (53118287/5000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2495582573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (594234839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1691681543/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6614473333/10000000000) := imul_px (-1691681543/2500000000) (-6614473333/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (252943937/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (100593247/2500000000) := imul_nn (252943937/10000000000) (100593247/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (808318457/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3385526667/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (252943937/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (100593247/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15234456606973009133/1024000000000000000) := imul_nn (1900049953249884351/128000000000000000) (15234456606973009133/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2423363/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4699/2048) (17475/1048576) (by norm_num) hx3
  have hc3r : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1623834351/2500000000) := cos_encl2 _ (4699/2048) (isub (-1686509893/2500000000) (-1623834351/2500000000) (imul_py (-103455441/156250000) (-413764297/625000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-31222837/2500000000) (31222837/2500000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802184253/5000000000) := sin_encl2 _ (4699/2048) (iadd (7382638873/10000000000) (3802184253/5000000000) (imul_nn (3746491673/5000000000) (7494024033/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-110344473/10000000000) (110344473/10000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1623834351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3802184253/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1818186049/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3383069017/10000000000) := imul_px (-1818186049/5000000000) (-3383069017/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1922608117/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4099044063/10000000000) := imul_nn (1922608117/5000000000) (4099044063/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-40309827/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (49153/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4098160171/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4501417051/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961187195283092813/51200000000000000) := imul_nn (2397596097555237861/128000000000000000) (961187195283092813/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6508745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12669/2048) (22217/1048576) (by norm_num) hx4
  have hc4r : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994679589/2000000000) := cos_encl2 _ (12669/2048) (isub (9930060719/10000000000) (1994679589/2000000000) (imul_nn (4975306159/5000000000) (4976423173/5000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-20551599/10000000000) (20551599/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758877569/10000000000) := sin_encl2 _ (12669/2048) (iadd (-147606597/1250000000) (-758877569/10000000000) (imul_py (-484987017/5000000000) (-969756311/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-105439371/5000000000) (105439371/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994679589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-758877569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (435992119/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (914564927/2000000000) := imul_nn (435992119/1000000000) (914564927/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-108284713/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-333194981/10000000000) := imul_px (-108284713/2000000000) (-333194981/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (98920573/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (915056457/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1778368303/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (416822207/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2231807553173600633/102400000000000000) := imul_nn (5567045739106324653/256000000000000000) (2231807553173600633/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1518523/524288) (1544261/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2991/1024) (12869/524288) (by norm_num) hx5
  have hc5r : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303149549/312500000) := cos_encl2 _ (2991/1024) (isub (-122639867/125000000) (-303149549/312500000) (imul_py (-9757457157/10000000000) (-9754517771/10000000000) pt64.1 hd5.1 (by norm_num)) (imul_px (-53732203/10000000000) (53732203/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1214286931/5000000000) := sin_encl2 _ (2991/1024) (iadd (974453887/5000000000) (1214286931/5000000000) (imul_nn (1094205547/5000000000) (1094535271/5000000000) pt64.2 hd5.1 (by norm_num)) (imul_nx (-5987583/250000000) (5987583/250000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-303149549/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1214286931/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-158712509/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3730725379/10000000000) := imul_px (-158712509/400000000) (-3730725379/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (374755201/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (982156793/10000000000) := imul_nn (374755201/5000000000) (982156793/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-2197961/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (422278453/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (134570219/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5150378863/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4969265711959556063/204800000000000000) := imul_nn (6197696004056611539/256000000000000000) (4969265711959556063/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5620339/1048576) (5677453/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11033/2048) (28557/1048576) (by norm_num) hx6
  have hc6r : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6460201873/10000000000) := cos_encl2 _ (11033/2048) (isub (3016293193/5000000000) (6460201873/10000000000) (imul_nn (1561308921/2500000000) (249902103/400000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-106324649/5000000000) (106324649/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-954395549/1250000000) := sin_encl2 _ (11033/2048) (iadd (-7978352709/10000000000) (-954395549/1250000000) (imul_py (-3904103189/5000000000) (-7805310723/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-170146331/10000000000) (170146331/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6460201873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-954395549/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (520494449/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (294744841/1250000000) := imul_nn (520494449/2500000000) (294744841/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-2912080269/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-527012519/2000000000) := imul_px (-2912080269/10000000000) (-527012519/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2070987991/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1601257817/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1394166739/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (628829067/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6745984009240595217/256000000000000000) := imul_nn (6730903205579096961/256000000000000000) (6745984009240595217/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1278277/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (609/512) (31045/1048576) (by norm_num) hx7
  have hc7r : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996475489/10000000000) := cos_encl2 _ (609/512) (isub (3445243737/10000000000) (3996475489/10000000000) (imul_nn (3720044041/10000000000) (744335037/2000000000) pt70.1 hd7.1 (by norm_num)) (imul_px (-17175019/625000000) (17175019/625000000) pt70.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878368547/2000000000) := sin_encl2 _ (609/512) (iadd (4583700411/5000000000) (1878368547/2000000000) (imul_nn (9277587787/10000000000) (928165577/1000000000) pt70.2 hd7.1 (by norm_num)) (imul_px (-22037393/2000000000) (22037393/2000000000) pt70.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3996475489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1878368547/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1085032657/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (334387269/2500000000) := imul_nn (1085032657/10000000000) (334387269/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (2887148207/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (125731291/400000000) := imul_nn (2887148207/10000000000) (125731291/400000000) hp7 hs7 (by norm_num)
  have hS7 : (394502581/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (454006471/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2140657473/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5658598543/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28835615858486641309/1024000000000000000) := imul_nn (7192788292667318559/256000000000000000) (28835615858486641309/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (777017/262144) (793543/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6135/2048) (8263/262144) (by norm_num) hx8
  have hc8r : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842859741/10000000000) := cos_encl2 _ (6135/2048) (isub (-1987896189/2000000000) (-9842859741/10000000000) (imul_py (-9893627831/10000000000) (-1977742571/2000000000) pt73.1 hd8.1 (by norm_num)) (imul_px (-22926557/5000000000) (22926557/5000000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1766547339/10000000000) := sin_encl2 _ (6135/2048) (iadd (1142113683/10000000000) (1766547339/10000000000) (imul_nn (726984589/5000000000) (363672961/2500000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-62371099/2000000000) (62371099/2000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842859741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1766547339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3085857181/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-71589837/250000000) := imul_px (-3085857181/10000000000) (-71589837/250000000) hp8 hc8 (by norm_num)
  have hi8 : (41534541/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (10969009/200000000) := imul_nn (41534541/1250000000) (10969009/200000000) hp8 hs8 (by norm_num)
  have hS8 : (70163467/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (167647123/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2306795637/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (6207048993/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30468913213933718237/1024000000000000000) := imul_nn (1900049953250686839/64000000000000000) (30468913213933718237/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2423363/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4699/1024) (17475/524288) (by norm_num) hx9
  have hc9r : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-900625199/10000000000) := cos_encl2 _ (4699/1024) (isub (-390712223/2500000000) (-900625199/10000000000) (imul_py (-1232079241/10000000000) (-24627897/200000000) pt76.1 hd9.1 (by norm_num)) (imul_nx (-330769651/10000000000) (330769651/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938615011/5000000000) := sin_encl2 _ (4699/1024) (iadd (-1992975023/2000000000) (-4938615011/5000000000) (imul_py (-9923808783/10000000000) (-4959148177/5000000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-10266583/2500000000) (10266583/2500000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-900625199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938615011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-22705223/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-244321863/10000000000) := imul_px (-22705223/500000000) (-244321863/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-579082757/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2679497811/10000000000) := imul_px (-579082757/2000000000) (-2679497811/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-383940993/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1432149367/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1718177489/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1763775591/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10r : (796464183666316749/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (15964973742280402623/512000000000000000) := imul_nn (796464183666316749/25600000000000000) (15964973742280402623/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1567395/262144) (1585757/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12317/2048) (9181/262144) (by norm_num) hx10
  have hc10r : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946678433/2000000000) := cos_encl2 _ (12317/2048) (isub (9541304699/10000000000) (1946678433/2000000000) (imul_nn (9634392251/10000000000) (9640304613/10000000000) pt79.1 hd10.1 (by norm_num)) (imul_nx (-1454493/156250000) (1454493/156250000) pt79.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1159328929/5000000000) := sin_encl2 _ (12317/2048) (iadd (-299554763/1000000000) (-1159328929/5000000000) (imul_py (-265791779/1000000000) (-1328143849/5000000000) pt79.2 hd10.1 (by norm_num)) (imul_px (-4220373/125000000) (4220373/125000000) pt79.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9541304699/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1946678433/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299554763/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1159328929/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2431406153/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (533082503/2000000000) := imul_nn (2431406153/10000000000) (533082503/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (-820307043/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-295431241/5000000000) := imul_px (-820307043/10000000000) (-295431241/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (51186629/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2048780941/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (448935223/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (29366887/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-448170831/2500000000) (-831782721/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (606588647/500000000) (39768615433/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (2431406153/1000000000) (533082503/200000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (17326575573/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (32795478931/5000000000) := iadd (17326575573/5000000000) (32795478931/5000000000) (iadd (646193101/625000000) (4867104089/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1729048337/625000000) (27744575497/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1284801307/10000000000) (-91189967/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (-820307043/1000000000) (-295431241/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (13257093/3906250) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (64977022731/10000000000) := isub (13257093/3906250) (64977022731/10000000000) (isub (1401476663/500000000) (56773952301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-145764747/1250000000) (-987758749/10000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-694286973/625000000) (-1995891919/2500000000) hT hi10 (by norm_num)
  have hY := iadd (-1534338693/1250000000) (-358853057/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (16426238053/5000000000) (7218999091/2000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (240037883/10000000000) (89721083/2500000000) hM hi10 (by norm_num)
  have hYI := isub (16246795887/5000000000) (8963739393/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-918226590157/5000000000) (-1827950592041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16889648437/10000000000) (3173904419/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-489490529003/10000000000) (-222224515843/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-2082860919/10000000000) (-997945959/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-245786694961/5000000000) (-89089395529/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4106559513/10000000000) (105747057/156250000) hwi hr10 (by norm_num)
  have g4 := imul_nx (54003371189/5000000000) (37661386949/2500000000) hw hi10 (by norm_num)
  have hZI := isub (-146538988283/10000000000) (-10123893073/1000000000) g3 g4 (by norm_num)
  have hPR2 : (35042369441/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (68016254487/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7394760529/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (374113821/78125000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35042369441/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7394760529/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (9/16) (19/32) (13867/1024) (1148577/4194304) (35042369441/10000000000) (7394760529/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13867/1024) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13867/1024) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp56 rp57 h1 h2
  have hx2r : (4805935976405923569/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (4805935976405923569/512000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3253883/1048576) (3276165/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6377/2048) (11141/1048576) (by norm_num) hx2
  have hc2r : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996304801/5000000000) := cos_encl2 _ (6377/2048) (isub (-4999542707/5000000000) (-4996304801/5000000000) (imul_py (-499806481/500000000) (-2498891349/2500000000) pt82.1 hd2.1 (by norm_num)) (imul_px (-1477897/5000000000) (1477897/5000000000) pt82.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (192201531/5000000000) := sin_encl2 _ (6377/2048) (iadd (17197189/1000000000) (192201531/5000000000) (imul_nn (34772453/1250000000) (2173401/78125000) pt82.2 hd2.1 (by norm_num)) (imul_nx (-53103867/5000000000) (53103867/5000000000) pt82.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4996304801/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (192201531/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3385329843/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-662128459/1000000000) := imul_px (-3385329843/5000000000) (-662128459/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (113951697/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (130145019/5000000000) := imul_nn (113951697/10000000000) (130145019/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1614670157/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (337871541/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (113951697/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (130145019/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (7617228303473878663/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (7617228303473878663/512000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2423241/1048576) (2458167/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4767/2048) (17463/1048576) (by norm_num) hx3
  have hc3r : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6744249717/10000000000) := cos_encl2 _ (4767/2048) (isub (-6987354329/10000000000) (-6744249717/10000000000) (imul_py (-2197209/3200000) (-6865325921/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-30269051/2500000000) (30269051/2500000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1476888441/2000000000) := sin_encl2 _ (4767/2048) (iadd (7154731807/10000000000) (1476888441/2000000000) (imul_nn (908635363/1250000000) (1817522777/2500000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-114351097/10000000000) (114351097/10000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6744249717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1476888441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3766449937/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1756356971/5000000000) := imul_px (-3766449937/10000000000) (-1756356971/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3726511803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (497561927/1250000000) := imul_nn (3726511803/10000000000) (497561927/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-537109623/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-33499633/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7680927/20000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2120392727/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp62 rp63 h1 h2
  have hx4r : (9611871952818295293/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (9611871952818295293/512000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6508317/1048576) (6552803/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12755/2048) (22243/1048576) (by norm_num) hx4
  have hc4r : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998243173/5000000000) := cos_encl2 _ (12755/2048) (isub (9970850911/10000000000) (4998243173/5000000000) (imul_nn (1996509081/2000000000) (2496197963/2500000000) pt84.1 hd4.1 (by norm_num)) (imul_nx (-5847247/5000000000) (5847247/5000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169686389/5000000000) := sin_encl2 _ (12755/2048) (iadd (-152620633/2000000000) (-169686389/5000000000) (imul_py (-55129999/1000000000) (-551175953/10000000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-8472127/400000000) (8472127/400000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4998243173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-169686389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (87556613/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4583410717/10000000000) := imul_nn (87556613/200000000) (4583410717/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-17494223/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-149005993/10000000000) := imul_px (-17494223/500000000) (-149005993/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3840721027/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (889882437/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (21816119/62500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4091779461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp65 rp66 h1 h2
  have hx5r : (22318075531710726789/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (22318075531710726789/1024000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (772089/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3041/1024) (6407/262144) (by norm_num) hx5
  have hc5r : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4903965879/5000000000) := cos_encl2 _ (3041/1024) (isub (-2473618079/2500000000) (-4903965879/5000000000) (imul_py (-4926336707/5000000000) (-492486533/500000000) pt85.1 hd5.1 (by norm_num)) (imul_px (-20899451/5000000000) (20899451/5000000000) pt85.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (487754831/2500000000) := sin_encl2 _ (3041/1024) (iadd (367223691/2500000000) (487754831/2500000000) (imul_nn (427425411/2500000000) (427553111/2500000000) pt85.2 hd5.1 (by norm_num)) (imul_nx (-1505043/62500000) (1505043/62500000) pt85.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4903965879/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (487754831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4001493777/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-377193163/1000000000) := imul_px (-4001493777/10000000000) (-377193163/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (282453567/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (789025573/10000000000) := imul_nn (282453567/5000000000) (789025573/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-643091/40000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (135496111/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2027743087/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2440402517/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp68 rp69 h1 h2
  have hx6r : (24846328559772486907/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (24846328559772486907/1024000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5677125/1048576) (5734331/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1393/256) (28603/1048576) (by norm_num) hx6
  have hc6r : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343240851/500000000) := cos_encl2 _ (1393/256) (isub (6455444813/10000000000) (343240851/500000000) (imul_nn (6658891757/10000000000) (1665342519/2500000000) pt86.1 hd6.1 (by norm_num)) (imul_nx (-6357717/312500000) (6357717/312500000) pt86.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7273810649/10000000000) := sin_encl2 _ (1393/256) (iadd (-1910000613/2500000000) (-7273810649/10000000000) (imul_py (-1491658791/2000000000) (-3727759573/5000000000) pt86.2 hd6.1 (by norm_num)) (imul_px (-181708497/10000000000) (181708497/10000000000) pt86.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (343240851/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7273810649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2227915509/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (31320529/125000000) := imul_nn (2227915509/10000000000) (31320529/125000000) hp6 hc6 (by norm_num)
  have hi6 : (-2788583209/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2510351497/10000000000) := imul_px (-2788583209/10000000000) (-2510351497/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2067142759/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (25464983/80000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (253380593/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2370453537/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp71 rp72 h1 h2
  have hx7r : (26983936036937073593/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (26983936036937073593/1024000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (638803/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (639/512) (15533/524288) (by norm_num) hx7
  have hc7r : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (431590459/1250000000) := cos_encl2 _ (639/512) (isub (180586827/625000000) (431590459/1250000000) (imul_nn (63407209/200000000) (1585876227/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-140485609/5000000000) (140485609/5000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9577638481/10000000000) := sin_encl2 _ (639/512) (iadd (586596143/625000000) (9577638481/10000000000) (imul_nn (9479507311/10000000000) (4741834729/5000000000) pt87.2 hd7.1 (by norm_num)) (imul_px (-93969023/10000000000) (93969023/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (431590459/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9577638481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (909973841/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (14444563/125000000) := imul_nn (909973841/10000000000) (14444563/125000000) hp7 hc7 (by norm_num)
  have hi7 : (591169527/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1602732399/5000000000) := imul_nn (591169527/2000000000) (1602732399/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (14885583/50000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (867737583/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (21113753/50000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1115183667/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8r : (28835615858461320167/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (28835615858461320167/1024000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1587039/524288) (1620129/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (783/256) (16545/524288) (by norm_num) hx8
  have hc8r : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934451599/10000000000) := cos_encl2 _ (783/256) (isub (-9991737651/10000000000) (-9934451599/10000000000) (imul_py (-9965575679/10000000000) (-9960613571/10000000000) pt88.1 hd8.1 (by norm_num)) (imul_px (-6540493/2500000000) (6540493/2500000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (45740837/400000000) := sin_encl2 _ (783/256) (iadd (128534781/2500000000) (45740837/400000000) (imul_nn (6628989/80000000) (103629553/1250000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-314484501/10000000000) (314484501/10000000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9934451599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (45740837/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3102081039/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-578048079/2000000000) := imul_px (-3102081039/10000000000) (-578048079/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (149579033/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (355022791/10000000000) := imul_nn (149579033/10000000000) (355022791/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-124964439/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9052797/62500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4372329633/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2965470563/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (7617228303477095807/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15268513587915584339/512000000000000000) := imul_nn (7617228303477095807/256000000000000000) (15268513587915584339/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4846483/1048576) (4916333/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4767/1024) (34925/1048576) (by norm_num) hx9
  have hc9r : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7437521/312500000) := cos_encl2 _ (4767/1024) (isub (-451686289/5000000000) (-7437521/312500000) (imul_py (-35677809/625000000) (-285264153/5000000000) pt89.1 hd9.1 (by norm_num)) (imul_nx (-166263817/5000000000) (166263817/5000000000) pt89.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959142569/10000000000) := sin_encl2 _ (4767/1024) (iadd (-2500676671/2500000000) (-9959142569/10000000000) (imul_py (-2495923377/2500000000) (-1995631149/2000000000) pt89.2 hd9.1 (by norm_num)) (imul_nx (-2376647/1250000000) (2376647/1250000000) pt89.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7437521/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9959142569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-6562143/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-64564891/10000000000) := imul_px (-6562143/250000000) (-64564891/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-14532031/50000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2701719071/10000000000) := imul_px (-14532031/50000000) (-2701719071/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-387450159/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1383882629/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1465923433/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (645844411/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10r : (3192994748453545637/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8000331905610912081/256000000000000000) := imul_nn (3192994748453545637/102400000000000000) (8000331905610912081/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (198195/32768) (200493/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (12459/2048) (1149/32768) (by norm_num) hx10
  have hc10r : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974167747/2000000000) := cos_encl2 _ (12459/2048) (isub (9725701249/10000000000) (1974167747/2000000000) (imul_nn (9795257241/10000000000) (9801282743/10000000000) pt90.1 hd10.1 (by norm_num)) (imul_nx (-8694499/1250000000) (8694499/1250000000) pt90.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1638748803/10000000000) := sin_encl2 _ (12459/2048) (iadd (-232732631/1000000000) (-1638748803/10000000000) (imul_py (-1983647297/10000000000) (-247803477/1250000000) pt90.2 hd10.1 (by norm_num)) (imul_px (-343679013/10000000000) (343679013/10000000000) pt90.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1974167747/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1638748803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1239197919/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (675762793/2500000000) := imul_nn (1239197919/5000000000) (675762793/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-159329979/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-20880079/500000000) := imul_px (-159329979/2500000000) (-20880079/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2090945679/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4086933801/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (828603517/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (112464819/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp92 rp93 h1 h2
  have hx11r : (16625806873941008639/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16662974250682078587/512000000000000000) := imul_nn (16625806873941008639/512000000000000000) (16662974250682078587/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (553831/524288) (592025/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1119/1024) (19097/524288) (by norm_num) hx11
  have hc11r : (427377757/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923662471/10000000000) := cos_encl2 _ (1119/1024) (isub (427377757/1000000000) (4923662471/10000000000) (imul_nn (4597194171/10000000000) (460024587/1000000000) pt91.1 hd11.1 (by norm_num)) (imul_px (-323416601/10000000000) (323416601/10000000000) pt91.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4352804659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4523312029/5000000000) := sin_encl2 _ (1119/1024) (iadd (4352804659/5000000000) (4523312029/5000000000) (imul_nn (2218292901/2500000000) (2219765443/2500000000) pt91.2 hd11.1 (by norm_num)) (imul_px (-83781143/5000000000) (83781143/5000000000) pt91.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (427377757/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (4923662471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4352804659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4523312029/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1029164457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (1277924441/10000000000) := imul_nn (1029164457/10000000000) (1277924441/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (524097449/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (146751809/625000000) := imul_nn (524097449/2500000000) (146751809/625000000) hp11 hs11 (by norm_num)
  have hS11 : (390013767/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2682429121/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2924993313/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5159649419/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-2347125481/10000000000) (-633772371/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (39610236593/10000000000) (70028132447/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (11320809027/10000000000) (14057168851/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (48583920139/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (20704439139/2500000000) := iadd (48583920139/10000000000) (20704439139/2500000000) (iadd (4657888889/1250000000) (13752117541/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8450501417/2000000000) (72813281101/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-2257346621/10000000000) (-1188278533/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (5765071939/2500000000) (1614269899/625000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8806233617/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (26005169983/5000000000) := isub (8806233617/5000000000) (26005169983/5000000000) (isub (21720392809/5000000000) (37535313861/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-559091943/10000000000) (-20904903/500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (28389294239/10000000000) (7967018131/2500000000) hT hi11 (by norm_num)
  have hY := iadd (3478775287/1250000000) (491405851/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (3484234259/2500000000) (8672164981/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-1027262663/10000000000) (-425829177/5000000000) hM hi11 (by norm_num)
  have hYI := isub (1478859539/1000000000) (146972741/80000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-922330799103/5000000000) (-1836140680313/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8463745117/5000000000) (25447998047/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-235733814173/10000000000) (-94484536311/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (3548661779/10000000000) (5975263599/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-116092576197/5000000000) (-182993809023/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1742117129/10000000000) (813015467/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-27070742653/625000000) (-192463329311/5000000000) hw hi11 (by norm_num)
  have hZI := isub (386668775751/10000000000) (109095986079/2500000000) g3 g4 (by norm_num)
  have hPR2 : (31099954479/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (67516338673/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2838994957/2500000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (11980495311/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31099954479/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2838994957/2500000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (9/16) (19/32) (6949/512) (4354485/16777216) (31099954479/10000000000) (2838994957/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (13867/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (13867/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4805935976418542539/512000000000000000) := imul_nn (1198798048776814713/128000000000000000) (4805935976418542539/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3231855/1048576) (3254161/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3167/1024) (11153/1048576) (by norm_num) hx2
  have hc2r : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2495582573/2500000000) := cos_encl2 _ (3167/1024) (isub (-9993276299/10000000000) (-2495582573/2500000000) (imul_py (-2497021447/2500000000) (-9987520803/10000000000) pt55.1 hd2.1 (by norm_num)) (imul_px (-5190511/10000000000) (5190511/10000000000) pt55.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (594234839/10000000000) := sin_encl2 _ (3167/1024) (iadd (190867043/5000000000) (594234839/10000000000) (imul_nn (24398533/500000000) (97599653/2000000000) pt55.2 hd2.1 (by norm_num)) (imul_nx (-53118287/5000000000) (53118287/5000000000) pt55.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9993276299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2495582573/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (190867043/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (594234839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1324345867/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-16181847/25000000) := imul_px (-1324345867/2000000000) (-16181847/25000000) hp2 hc2 (by norm_num)
  have hi2 : (24752387/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (393750973/10000000000) := imul_nn (24752387/1000000000) (393750973/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (675654133/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8818153/25000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (24752387/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (393750973/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15234456606973009133/1024000000000000000) := imul_nn (1900049953249884351/128000000000000000) (15234456606973009133/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2423363/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4699/2048) (17475/1048576) (by norm_num) hx3
  have hc3r : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1623834351/2500000000) := cos_encl2 _ (4699/2048) (isub (-1686509893/2500000000) (-1623834351/2500000000) (imul_py (-103455441/156250000) (-413764297/625000000) pt58.1 hd3.1 (by norm_num)) (imul_px (-31222837/2500000000) (31222837/2500000000) pt58.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3802184253/5000000000) := sin_encl2 _ (4699/2048) (iadd (7382638873/10000000000) (3802184253/5000000000) (imul_nn (3746491673/5000000000) (7494024033/10000000000) pt58.2 hd3.1 (by norm_num)) (imul_nx (-110344473/10000000000) (110344473/10000000000) pt58.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1686509893/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1623834351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7382638873/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3802184253/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-54900753/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3268893551/10000000000) := imul_px (-54900753/156250000) (-3268893551/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (148617749/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3960705443/10000000000) := imul_nn (148617749/400000000) (3960705443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-135377527/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (258367649/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (792593519/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (136076763/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp98 rp99 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (961187195283092813/51200000000000000) := imul_nn (2397596097555237861/128000000000000000) (961187195283092813/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6508745/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12669/2048) (22217/1048576) (by norm_num) hx4
  have hc4r : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994679589/2000000000) := cos_encl2 _ (12669/2048) (isub (9930060719/10000000000) (1994679589/2000000000) (imul_nn (4975306159/5000000000) (4976423173/5000000000) pt61.1 hd4.1 (by norm_num)) (imul_nx (-20551599/10000000000) (20551599/10000000000) pt61.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-758877569/10000000000) := sin_encl2 _ (12669/2048) (iadd (-147606597/1250000000) (-758877569/10000000000) (imul_py (-484987017/5000000000) (-969756311/10000000000) pt61.2 hd4.1 (by norm_num)) (imul_px (-105439371/5000000000) (105439371/5000000000) pt61.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930060719/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1994679589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-147606597/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-758877569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1043768703/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4378951931/10000000000) := imul_nn (1043768703/2500000000) (4378951931/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-518468989/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-63813721/2000000000) := imul_px (-518468989/10000000000) (-63813721/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (807939457/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (231865979/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1722249303/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4035387811/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2231807553173600633/102400000000000000) := imul_nn (5567045739106324653/256000000000000000) (2231807553173600633/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1518523/524288) (1544261/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (2991/1024) (12869/524288) (by norm_num) hx5
  have hc5r : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-303149549/312500000) := cos_encl2 _ (2991/1024) (isub (-122639867/125000000) (-303149549/312500000) (imul_py (-9757457157/10000000000) (-9754517771/10000000000) pt64.1 hd5.1 (by norm_num)) (imul_px (-53732203/10000000000) (53732203/10000000000) pt64.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1214286931/5000000000) := sin_encl2 _ (2991/1024) (iadd (974453887/5000000000) (1214286931/5000000000) (imul_nn (1094205547/5000000000) (1094535271/5000000000) pt64.2 hd5.1 (by norm_num)) (imul_nx (-5987583/250000000) (5987583/250000000) pt64.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-122639867/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-303149549/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (974453887/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1214286931/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3773187363/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1773864707/5000000000) := imul_px (-3773187363/10000000000) (-1773864707/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (89093267/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (58373811/625000000) := imul_nn (89093267/1250000000) (58373811/625000000) hp5 hs5 (by norm_num)
  have hS5 : (133254961/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (544795083/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2078622371/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4969368787/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4969265711959556063/204800000000000000) := imul_nn (6197696004056611539/256000000000000000) (4969265711959556063/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5620339/1048576) (5677453/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11033/2048) (28557/1048576) (by norm_num) hx6
  have hc6r : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6460201873/10000000000) := cos_encl2 _ (11033/2048) (isub (3016293193/5000000000) (6460201873/10000000000) (imul_nn (1561308921/2500000000) (249902103/400000000) pt67.1 hd6.1 (by norm_num)) (imul_nx (-106324649/5000000000) (106324649/5000000000) pt67.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-954395549/1250000000) := sin_encl2 _ (11033/2048) (iadd (-7978352709/10000000000) (-954395549/1250000000) (imul_py (-3904103189/5000000000) (-7805310723/10000000000) pt67.2 hd6.1 (by norm_num)) (imul_px (-170146331/10000000000) (170146331/10000000000) pt67.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3016293193/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6460201873/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7978352709/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-954395549/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1968606041/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2786949/12500000) := imul_nn (1968606041/10000000000) (2786949/12500000) hp6 hc6 (by norm_num)
  have hi6 : (-86047087/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-249157323/1000000000) := imul_px (-86047087/312500000) (-249157323/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2235115963/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1659574683/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (701868979/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2477795557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6745984009240595217/256000000000000000) := imul_nn (6730903205579096961/256000000000000000) (6745984009240595217/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1216187/1048576) (1278277/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (609/512) (31045/1048576) (by norm_num) hx7
  have hc7r : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996475489/10000000000) := cos_encl2 _ (609/512) (isub (3445243737/10000000000) (3996475489/10000000000) (imul_nn (3720044041/10000000000) (744335037/2000000000) pt70.1 hd7.1 (by norm_num)) (imul_px (-17175019/625000000) (17175019/625000000) pt70.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1878368547/2000000000) := sin_encl2 _ (609/512) (iadd (4583700411/5000000000) (1878368547/2000000000) (imul_nn (9277587787/10000000000) (928165577/1000000000) pt70.2 hd7.1 (by norm_num)) (imul_px (-22037393/2000000000) (22037393/2000000000) pt70.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (3445243737/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (3996475489/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583700411/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1878368547/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (1021018113/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1258636793/10000000000) := imul_nn (1021018113/10000000000) (1258636793/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2716812803/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (591567187/2000000000) := imul_nn (2716812803/10000000000) (591567187/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (814033519/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4577786159/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4120550761/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1358907873/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28835615858486641309/1024000000000000000) := imul_nn (7192788292667318559/256000000000000000) (28835615858486641309/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (777017/262144) (793543/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6135/2048) (8263/262144) (by norm_num) hx8
  have hc8r : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842859741/10000000000) := cos_encl2 _ (6135/2048) (isub (-1987896189/2000000000) (-9842859741/10000000000) (imul_py (-9893627831/10000000000) (-1977742571/2000000000) pt73.1 hd8.1 (by norm_num)) (imul_px (-22926557/5000000000) (22926557/5000000000) pt73.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1766547339/10000000000) := sin_encl2 _ (6135/2048) (iadd (1142113683/10000000000) (1766547339/10000000000) (imul_nn (726984589/5000000000) (363672961/2500000000) pt73.2 hd8.1 (by norm_num)) (imul_nx (-62371099/2000000000) (62371099/2000000000) pt73.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1987896189/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842859741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (1142113683/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (1766547339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2891706551/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-335428367/1250000000) := imul_px (-2891706551/10000000000) (-335428367/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (1245483/40000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (64242999/1250000000) := imul_nn (1245483/40000000) (64242999/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (14577101/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1894359223/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4431921511/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1487393871/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30468913213933718237/1024000000000000000) := imul_nn (1900049953250686839/64000000000000000) (30468913213933718237/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2423363/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4699/1024) (17475/524288) (by norm_num) hx9
  have hc9r : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-900625199/10000000000) := cos_encl2 _ (4699/1024) (isub (-390712223/2500000000) (-900625199/10000000000) (imul_py (-1232079241/10000000000) (-24627897/200000000) pt76.1 hd9.1 (by norm_num)) (imul_nx (-330769651/10000000000) (330769651/10000000000) pt76.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938615011/5000000000) := sin_encl2 _ (4699/1024) (iadd (-1992975023/2000000000) (-4938615011/5000000000) (imul_py (-9923808783/10000000000) (-4959148177/5000000000) pt76.2 hd9.1 (by norm_num)) (imul_nx (-10266583/2500000000) (10266583/2500000000) pt76.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-390712223/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-900625199/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1992975023/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938615011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-84794113/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-11405447/500000000) := imul_px (-84794113/2000000000) (-11405447/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-168954823/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1250844677/5000000000) := imul_px (-168954823/625000000) (-1250844677/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-23259/3906250) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1666250283/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1728644343/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (344788613/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_nx (-338457089/5000000000) (302367/125000000) hM hS9 (by norm_num)
  have e2 := imul_nn (23356956181/10000000000) (11672811759/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (-763147017/2000000000) (-102649023/500000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (9432153459/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (348925437/78125000) := iadd (9432153459/5000000000) (348925437/78125000) (iadd (22680042003/10000000000) (11678859099/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-806331383/10000000000) (4512869663/2000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1400703741/10000000000) (-162060407/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-1520593407/625000000) (-11257602093/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (22357114431/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (6036818321/1250000000) := isub (22357114431/10000000000) (6036818321/1250000000) (isub (-31617951/2000000000) (2995631507/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21385213/2500000000) (172238043/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3660775829/1000000000) (-33802122951/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-18261108719/5000000000) (-8407471227/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5741406079/10000000000) (-3082143841/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (938133507/10000000000) (21964127/200000000) hM hi9 (by norm_num)
  have hYI := isub (-6839612429/10000000000) (-1005069337/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-459098646641/2500000000) (-1827891998291/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1583404541/625000000) (33854980469/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (5211981327/1250000000) (77857725043/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-9151939573/10000000000) (-6337898053/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (32543911043/10000000000) (7151982699/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-8970947/62500000) (-57790197/1000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (228640897619/5000000000) (49642835573/1000000000) hw hi9 (by norm_num)
  have hZI := isub (-1991454829/40000000) (-57232462151/1250000000) g3 g4 (by norm_num)
  have hPR2 : (35980581881/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (15896446319/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19757403963/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (47474911143/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (35980581881/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19757403963/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (19/32) (5/8) (13867/1024) (4551333/16777216) (35980581881/10000000000) (19757403963/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13867/1024) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13867/1024) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (4805935976405923569/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (4805935976405923569/512000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3253883/1048576) (3276165/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6377/2048) (11141/1048576) (by norm_num) hx2
  have hc2r : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996304801/5000000000) := cos_encl2 _ (6377/2048) (isub (-4999542707/5000000000) (-4996304801/5000000000) (imul_py (-499806481/500000000) (-2498891349/2500000000) pt82.1 hd2.1 (by norm_num)) (imul_px (-1477897/5000000000) (1477897/5000000000) pt82.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (192201531/5000000000) := sin_encl2 _ (6377/2048) (iadd (17197189/1000000000) (192201531/5000000000) (imul_nn (34772453/1250000000) (2173401/78125000) pt82.2 hd2.1 (by norm_num)) (imul_nx (-53103867/5000000000) (53103867/5000000000) pt82.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4999542707/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4996304801/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (17197189/1000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (192201531/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3312789281/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6479404107/10000000000) := imul_px (-3312789281/5000000000) (-6479404107/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (111509947/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (50942513/2000000000) := imul_nn (111509947/10000000000) (50942513/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1687210719/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3520595893/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (111509947/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (50942513/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (7617228303473878663/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (7617228303473878663/512000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2423241/1048576) (2458167/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4767/2048) (17463/1048576) (by norm_num) hx3
  have hc3r : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6744249717/10000000000) := cos_encl2 _ (4767/2048) (isub (-6987354329/10000000000) (-6744249717/10000000000) (imul_py (-2197209/3200000) (-6865325921/10000000000) pt83.1 hd3.1 (by norm_num)) (imul_px (-30269051/2500000000) (30269051/2500000000) pt83.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1476888441/2000000000) := sin_encl2 _ (4767/2048) (iadd (7154731807/10000000000) (1476888441/2000000000) (imul_nn (908635363/1250000000) (1817522777/2500000000) pt83.2 hd3.1 (by norm_num)) (imul_nx (-114351097/10000000000) (114351097/10000000000) pt83.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6987354329/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6744249717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (7154731807/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1476888441/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1819668017/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3394163079/10000000000) := imul_px (-1819668017/5000000000) (-3394163079/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3600745459/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1923078847/5000000000) := imul_nn (3600745459/10000000000) (1923078847/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-66228649/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (63216407/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1856127703/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4100870259/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp98 rp99 h1 h2
  have hx4r : (9611871952818295293/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (9611871952818295293/512000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6508317/1048576) (6552803/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12755/2048) (22243/1048576) (by norm_num) hx4
  have hc4r : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998243173/5000000000) := cos_encl2 _ (12755/2048) (isub (9970850911/10000000000) (4998243173/5000000000) (imul_nn (1996509081/2000000000) (2496197963/2500000000) pt84.1 hd4.1 (by norm_num)) (imul_nx (-5847247/5000000000) (5847247/5000000000) pt84.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-169686389/5000000000) := sin_encl2 _ (12755/2048) (iadd (-152620633/2000000000) (-169686389/5000000000) (imul_py (-55129999/1000000000) (-551175953/10000000000) pt84.2 hd4.1 (by norm_num)) (imul_px (-8472127/400000000) (8472127/400000000) pt84.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9970850911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4998243173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-152620633/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-169686389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4192224969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4389089199/10000000000) := imul_nn (4192224969/10000000000) (4389089199/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-20940657/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-142688627/10000000000) := imul_px (-20940657/625000000) (-142688627/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3927310373/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4515522013/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1688602447/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (15461647/39062500) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp100 rp101 h1 h2
  have hx5r : (22318075531710726789/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (22318075531710726789/1024000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (772089/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3041/1024) (6407/262144) (by norm_num) hx5
  have hc5r : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4903965879/5000000000) := cos_encl2 _ (3041/1024) (isub (-2473618079/2500000000) (-4903965879/5000000000) (imul_py (-4926336707/5000000000) (-492486533/500000000) pt85.1 hd5.1 (by norm_num)) (imul_px (-20899451/5000000000) (20899451/5000000000) pt85.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (487754831/2500000000) := sin_encl2 _ (3041/1024) (iadd (367223691/2500000000) (487754831/2500000000) (imul_nn (427425411/2500000000) (427553111/2500000000) pt85.2 hd5.1 (by norm_num)) (imul_nx (-1505043/62500000) (1505043/62500000) pt85.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2473618079/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4903965879/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (367223691/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (487754831/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3805216323/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-448364307/1250000000) := imul_px (-3805216323/10000000000) (-448364307/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (537197851/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (187580761/2500000000) := imul_nn (537197851/10000000000) (187580761/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (2441881/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (928607557/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (782880549/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1177126169/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp102 rp103 h1 h2
  have hx6r : (24846328559772486907/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (24846328559772486907/1024000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5677125/1048576) (5734331/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1393/256) (28603/1048576) (by norm_num) hx6
  have hc6r : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (343240851/500000000) := cos_encl2 _ (1393/256) (isub (6455444813/10000000000) (343240851/500000000) (imul_nn (6658891757/10000000000) (1665342519/2500000000) pt86.1 hd6.1 (by norm_num)) (imul_nx (-6357717/312500000) (6357717/312500000) pt86.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7273810649/10000000000) := sin_encl2 _ (1393/256) (iadd (-1910000613/2500000000) (-7273810649/10000000000) (imul_py (-1491658791/2000000000) (-3727759573/5000000000) pt86.2 hd6.1 (by norm_num)) (imul_px (-181708497/10000000000) (181708497/10000000000) pt86.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6455444813/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (343240851/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1910000613/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7273810649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (26332461/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1184600439/5000000000) := imul_nn (26332461/125000000) (1184600439/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2636734593/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-474730627/2000000000) := imul_px (-2636734593/10000000000) (-474730627/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (222869093/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (659561687/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (159708519/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2334851541/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp104 rp105 h1 h2
  have hx7r : (26983936036937073593/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (26983936036937073593/1024000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (638803/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (639/512) (15533/524288) (by norm_num) hx7
  have hc7r : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (431590459/1250000000) := cos_encl2 _ (639/512) (isub (180586827/625000000) (431590459/1250000000) (imul_nn (63407209/200000000) (1585876227/5000000000) pt87.1 hd7.1 (by norm_num)) (imul_px (-140485609/5000000000) (140485609/5000000000) pt87.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9577638481/10000000000) := sin_encl2 _ (639/512) (iadd (586596143/625000000) (9577638481/10000000000) (imul_nn (9479507311/10000000000) (4741834729/5000000000) pt87.2 hd7.1 (by norm_num)) (imul_px (-93969023/10000000000) (93969023/10000000000) pt87.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (180586827/625000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (431590459/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (586596143/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9577638481/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (856287383/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1087389391/10000000000) := imul_nn (856287383/10000000000) (1087389391/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (695364779/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3016349833/10000000000) := imul_nn (695364779/2500000000) (3016349833/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3084978313/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2192598913/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1014781817/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2675600687/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp106 rp107 h1 h2
  have hx8r : (28835615858461320167/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (28835615858461320167/1024000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1587039/524288) (1620129/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (783/256) (16545/524288) (by norm_num) hx8
  have hc8r : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934451599/10000000000) := cos_encl2 _ (783/256) (isub (-9991737651/10000000000) (-9934451599/10000000000) (imul_py (-9965575679/10000000000) (-9960613571/10000000000) pt88.1 hd8.1 (by norm_num)) (imul_px (-6540493/2500000000) (6540493/2500000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (45740837/400000000) := sin_encl2 _ (783/256) (iadd (128534781/2500000000) (45740837/400000000) (imul_nn (6628989/80000000) (103629553/1250000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-314484501/10000000000) (314484501/10000000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9991737651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9934451599/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (128534781/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (45740837/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-581381933/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-169274833/625000000) := imul_px (-581381933/2000000000) (-169274833/625000000) hp8 hc8 (by norm_num)
  have hi8 : (70084041/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (259911/7812500) := imul_nn (70084041/5000000000) (259911/7812500) hp8 hs8 (by norm_num)
  have hS8 : (22258581/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (838400249/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (83985907/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2841943727/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (7617228303477095807/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15268513587915584339/512000000000000000) := imul_nn (7617228303477095807/256000000000000000) (15268513587915584339/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4846483/1048576) (4916333/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4767/1024) (34925/1048576) (by norm_num) hx9
  have hc9r : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7437521/312500000) := cos_encl2 _ (4767/1024) (isub (-451686289/5000000000) (-7437521/312500000) (imul_py (-35677809/625000000) (-285264153/5000000000) pt89.1 hd9.1 (by norm_num)) (imul_nx (-166263817/5000000000) (166263817/5000000000) pt89.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9959142569/10000000000) := sin_encl2 _ (4767/1024) (iadd (-2500676671/2500000000) (-9959142569/10000000000) (imul_py (-2495923377/2500000000) (-1995631149/2000000000) pt89.2 hd9.1 (by norm_num)) (imul_nx (-2376647/1250000000) (2376647/1250000000) pt89.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-451686289/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7437521/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500676671/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9959142569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-245067443/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-60280437/10000000000) := imul_px (-245067443/10000000000) (-60280437/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2713540139/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-630609009/2500000000) := imul_px (-2713540139/10000000000) (-630609009/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-13399759/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1616520061/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1485755211/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1580725709/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp110 rp111 h1 h2
  have hx10r : (3192994748453545637/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8000331905610912081/256000000000000000) := imul_nn (3192994748453545637/102400000000000000) (8000331905610912081/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (198195/32768) (200493/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (12459/2048) (1149/32768) (by norm_num) hx10
  have hc10r : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974167747/2000000000) := cos_encl2 _ (12459/2048) (isub (9725701249/10000000000) (1974167747/2000000000) (imul_nn (9795257241/10000000000) (9801282743/10000000000) pt90.1 hd10.1 (by norm_num)) (imul_nx (-8694499/1250000000) (8694499/1250000000) pt90.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1638748803/10000000000) := sin_encl2 _ (12459/2048) (iadd (-232732631/1000000000) (-1638748803/10000000000) (imul_py (-1983647297/10000000000) (-247803477/1250000000) pt90.2 hd10.1 (by norm_num)) (imul_px (-343679013/10000000000) (343679013/10000000000) pt90.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9725701249/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1974167747/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-232732631/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-1638748803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2306325547/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1257692049/5000000000) := imul_nn (2306325547/10000000000) (1257692049/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-296536077/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-3886083/100000000) := imul_px (-296536077/5000000000) (-3886083/100000000) hp10 hs10 (by norm_num)
  have hS10 : (69978961/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4131904159/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (892683057/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1386421559/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-335717213/2000000000) (-209936883/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (12088706983/10000000000) (18816881667/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (2306325547/1000000000) (1257692049/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (8368344097/2500000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (30973928391/5000000000) := iadd (8368344097/2500000000) (30973928391/5000000000) (iadd (5205060459/5000000000) (18397007901/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1516247269/500000000) (56079300783/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-1126467517/10000000000) (-167378073/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-296536077/500000000) (-3886083/10000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (17272892263/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (789206123/125000000) := isub (17272892263/5000000000) (789206123/125000000) (isub (15329850763/5000000000) (572057683/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-102187479/1000000000) (-10810901/125000000) hM hr10 (by norm_num)
  have u2 := imul_px (-8049332809/10000000000) (-2631265281/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-9071207599/10000000000) (-3063701321/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (31232242539/10000000000) (34139461127/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (9108007/625000000) (240935563/10000000000) hM hi10 (by norm_num)
  have hYI := isub (968478343/312500000) (6798746603/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-230575375557/1250000000) (-1836082086563/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25391235351/10000000000) (33930664063/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-231994253227/5000000000) (-211730151131/5000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-2012333203/10000000000) (-1541757/15625000) hwi hi10 (by norm_num)
  have hZ := iadd (-466000839657/10000000000) (-212223513371/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (234241819/400000000) (4267432641/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (71351673831/10000000000) (109398267713/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-51771111119/5000000000) (-62816808549/10000000000) g3 g4 (by norm_num)
  have hPR2 : (16326868689/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (31473201013/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8343033083/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (11779340737/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16326868689/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8343033083/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (19/32) (5/8) (6949/512) (4275335/16777216) (16326868689/5000000000) (8343033083/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_G4x_c16
end EM

#print axioms EM.RB2_G4x_c16.tile0
#print axioms EM.RB2_G4x_c16.tile1
#print axioms EM.RB2_G4x_c16.tile2
#print axioms EM.RB2_G4x_c16.tile3
#print axioms EM.RB2_G4x_c16.tile4
#print axioms EM.RB2_G4x_c16.tile5
