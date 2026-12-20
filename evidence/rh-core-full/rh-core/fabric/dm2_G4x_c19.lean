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
namespace RB2_G4x_c19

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

theorem pt0 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1348928521/2000000000) ≤ Real.cos (4733/2048) ∧ Real.cos (4733/2048) ≤ (-1686160651/2500000000)) ∧ ((3691537489/5000000000) ≤ Real.sin (4733/2048) ∧ Real.sin (4733/2048) ≤ (7383074979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9971016809/10000000000) ≤ Real.cos (1589/256) ∧ Real.cos (1589/256) ≤ (997101681/1000000000)) ∧ ((-760804701/10000000000) ≤ Real.sin (1589/256) ∧ Real.sin (1589/256) ≤ (-7608047/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9807988149/10000000000) ≤ Real.cos (377/128) ∧ Real.cos (377/128) ≤ (-2451997037/2500000000)) ∧ ((78008907/400000000) ≤ Real.sin (377/128) ∧ Real.sin (377/128) ≤ (487555669/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((6458696171/10000000000) ≤ Real.cos (11089/2048) ∧ Real.cos (11089/2048) ≤ (1614674043/2500000000)) ∧ ((-7634477309/10000000000) ≤ Real.sin (11089/2048) ∧ Real.sin (11089/2048) ≤ (-1908619327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3448193517/10000000000) ≤ Real.cos (39/32) ∧ Real.cos (39/32) ≤ (1724096759/5000000000)) ∧ ((1877338131/2000000000) ≤ Real.sin (39/32) ∧ Real.sin (39/32) ≤ (293334083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-620890567/625000000) ≤ Real.cos (6199/2048) ∧ Real.cos (6199/2048) ≤ (-9934249071/10000000000)) ∧ ((286214013/2500000000) ≤ Real.sin (6199/2048) ∧ Real.sin (6199/2048) ≤ (1144856053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-225489807/2500000000) ≤ Real.cos (4733/1024) ∧ Real.cos (4733/1024) ≤ (-901959227/10000000000)) ∧ ((-9959240411/10000000000) ≤ Real.sin (4733/1024) ∧ Real.sin (4733/1024) ≤ (-995924041/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((121582977/125000000) ≤ Real.cos (3097/512) ∧ Real.cos (3097/512) ≤ (9726638161/10000000000)) ∧ ((-2322177879/10000000000) ≤ Real.sin (3097/512) ∧ Real.sin (3097/512) ≤ (-1161088939/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-124997087/125000000) ≤ Real.cos (1605/512) ∧ Real.cos (1605/512) ≤ (-9999766959/10000000000)) ∧ ((13653951/2000000000) ≤ Real.sin (1605/512) ∧ Real.sin (1605/512) ≤ (17067439/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-710383901/1000000000) ≤ Real.cos (4835/2048) ∧ Real.cos (4835/2048) ≤ (-7103839009/10000000000)) ∧ ((281525761/400000000) ≤ Real.sin (4835/2048) ∧ Real.sin (4835/2048) ≤ (3519072013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((1249883481/1250000000) ≤ Real.cos (1605/256) ∧ Real.cos (1605/256) ≤ (9999067849/10000000000)) ∧ ((-13653633/1000000000) ≤ Real.sin (1605/256) ∧ Real.sin (1605/256) ≤ (-136536329/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-4962201867/5000000000) ≤ Real.cos (3091/1024) ∧ Real.cos (3091/1024) ≤ (-9924403733/10000000000)) ∧ ((1227277691/10000000000) ≤ Real.sin (3091/1024) ∧ Real.sin (3091/1024) ≤ (306819423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((7055624223/10000000000) ≤ Real.cos (11255/2048) ∧ Real.cos (11255/2048) ≤ (220488257/312500000)) ∧ ((-442904859/625000000) ≤ Real.sin (11255/2048) ∧ Real.sin (11255/2048) ≤ (-7086477743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((521245947/2000000000) ≤ Real.cos (2677/2048) ∧ Real.cos (2677/2048) ≤ (325778717/1250000000)) ∧ ((9654406587/10000000000) ≤ Real.sin (2677/2048) ∧ Real.sin (2677/2048) ≤ (2413601647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-4998998971/5000000000) ≤ Real.cos (6393/2048) ∧ Real.cos (6393/2048) ≤ (-9997997941/10000000000)) ∧ ((200092869/10000000000) ≤ Real.sin (6393/2048) ∧ Real.sin (6393/2048) ≤ (20009287/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((46452867/5000000000) ≤ Real.cos (4835/1024) ∧ Real.cos (4835/1024) ≤ (18581147/2000000000)) ∧ ((-9999568417/10000000000) ≤ Real.sin (4835/1024) ∧ Real.sin (4835/1024) ≤ (-312486513/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1999799241/2000000000) ≤ Real.cos (6463/2048) ∧ Real.cos (6463/2048) ≤ (-2499749051/2500000000)) ∧ ((-141685911/10000000000) ≤ Real.sin (6463/2048) ∧ Real.sin (6463/2048) ≤ (-14168591/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((9995990067/10000000000) ≤ Real.cos (29/1024) ∧ Real.cos (29/1024) ≤ (2498997517/2500000000)) ∧ ((283165269/10000000000) ≤ Real.sin (29/1024) ∧ Real.sin (29/1024) ≤ (28316527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-2493119283/2500000000) ≤ Real.cos (3141/1024) ∧ Real.cos (3141/1024) ≤ (-9972477131/10000000000)) ∧ ((741417463/10000000000) ≤ Real.sin (3141/1024) ∧ Real.sin (3141/1024) ≤ (92677183/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((507903033/2500000000) ≤ Real.cos (1399/1024) ∧ Real.cos (1399/1024) ≤ (2031612133/10000000000)) ∧ ((4895726507/5000000000) ≤ Real.sin (1399/1024) ∧ Real.sin (1399/1024) ≤ (1958290603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (1198798048776814713/128000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3276389/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1589/512) (22117/1048576) (by norm_num) hx2
  have hc2r : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623906207/625000000) := cos_encl2 _ (1589/512) (isub (-10000781001/10000000000) (-623906207/625000000) (imul_py (-1249093947/1250000000) (-9990528737/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-321177/400000000) (321177/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (73931193/1250000000) := sin_encl2 _ (1589/512) (iadd (169822339/10000000000) (73931193/1250000000) (imul_nn (380593601/10000000000) (190339141/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105385631/5000000000) (105385631/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-623906207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (73931193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6345752133/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3099210481/5000000000) := imul_px (-6345752133/10000000000) (-3099210481/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (4217903/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (375289911/10000000000) := imul_nn (4217903/400000000) (375289911/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3654247867/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1900789519/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4217903/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (375289911/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (1900049953249884351/128000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2458179/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4733/2048) (34883/1048576) (by norm_num) hx3
  have hc3r : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495297561/10000000000) := cos_encl2 _ (4733/2048) (isub (-6990255517/10000000000) (-6495297561/10000000000) (imul_py (-1348928521/2000000000) (-6740910473/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-15350807/625000000) (15350807/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901862287/2500000000) := sin_encl2 _ (4733/2048) (iadd (1788653851/2500000000) (1901862287/2500000000) (imul_nn (7378989573/10000000000) (7383074979/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-224374169/10000000000) (224374169/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6495297561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901862287/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3399244121/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-305195457/1000000000) := imul_px (-3399244121/10000000000) (-305195457/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3361749169/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3699375041/10000000000) := imul_nn (3361749169/10000000000) (3699375041/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (127501873/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (187406117/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (433399593/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (509333119/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (2397596097555237861/128000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6552777/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1589/256) (44233/1048576) (by norm_num) hx4
  have hc4r : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001555251/5000000000) := cos_encl2 _ (1589/256) (isub (9930051507/10000000000) (5001555251/5000000000) (imul_nn (9962145199/10000000000) (997101681/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-8023423/2500000000) (8023423/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-339511643/10000000000) := sin_encl2 _ (1589/256) (iadd (-1181420839/10000000000) (-339511643/10000000000) (imul_py (-760804701/10000000000) (-760127781/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-210308069/5000000000) (210308069/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001555251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-339511643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (957139257/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4027479953/10000000000) := imul_nn (957139257/2500000000) (4027479953/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-475666919/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-130899591/10000000000) := imul_px (-475666919/10000000000) (-130899591/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2041780387/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4777104421/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (119661193/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3943765361/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (5567045739106324653/256000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (759289/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (377/128) (12807/262144) (by norm_num) hx5
  have hc5r : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701005529/10000000000) := cos_encl2 _ (377/128) (isub (-9903265943/10000000000) (-9701005529/10000000000) (imul_py (-9807988149/10000000000) (-9796283323/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-47638897/5000000000) (47638897/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429390249/10000000000) := sin_encl2 _ (377/128) (iadd (1468727711/10000000000) (2429390249/10000000000) (imul_nn (486973821/2500000000) (487555669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-479167573/10000000000) (479167573/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701005529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2429390249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-172206499/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3208298117/10000000000) := imul_px (-172206499/500000000) (-3208298117/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (242867419/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (844886509/10000000000) := imul_nn (242867419/5000000000) (844886509/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (319715397/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (49025197/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3477264663/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (478865187/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (6197696004056611539/256000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (716821/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11089/2048) (7125/131072) (by norm_num) hx6
  have hc6r : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6873702053/10000000000) := cos_encl2 _ (11089/2048) (isub (6034147733/10000000000) (6873702053/10000000000) (imul_nn (3224576807/5000000000) (1614674043/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-415005881/10000000000) (415005881/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272106483/10000000000) := sin_encl2 _ (11089/2048) (iadd (-7985568391/10000000000) (-7272106483/10000000000) (imul_py (-7634477309/10000000000) (-1524639513/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-175545541/5000000000) (175545541/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6873702053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7272106483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (880251483/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (424188773/2000000000) := imul_nn (880251483/5000000000) (424188773/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-246402043/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2121685713/10000000000) := imul_px (-246402043/1000000000) (-2121685713/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (7499793/31250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3689750169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1013244233/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2666966157/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (6730903205579096961/256000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (608083/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (39/32) (30893/524288) (by norm_num) hx7
  have hc7r : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4001292263/10000000000) := cos_encl2 _ (39/32) (isub (2889108699/10000000000) (4001292263/10000000000) (imul_nn (860551861/2500000000) (1724096759/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-110619749/2000000000) (110619749/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (191797421/200000000) := sin_encl2 _ (39/32) (iadd (4583607471/5000000000) (191797421/200000000) (imul_nn (1171299417/1250000000) (293334083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_px (-101590197/5000000000) (101590197/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4001292263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (191797421/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (189539071/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1115847713/10000000000) := imul_nn (189539071/2500000000) (1115847713/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1202824529/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2674344931/10000000000) := imul_nn (1202824529/5000000000) (2674344931/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (789522511/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2402798941/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3418893291/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (333831943/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (7192788292667318559/256000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107679/1048576) (3240097/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6199/2048) (66209/1048576) (by norm_num) hx8
  have hc8r : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842157393/10000000000) := cos_encl2 _ (6199/2048) (isub (-10006537371/10000000000) (-9842157393/10000000000) (imul_py (-620890567/625000000) (-2478611423/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-72288299/10000000000) (72288299/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (221515331/1250000000) := sin_encl2 _ (6199/2048) (iadd (515307249/10000000000) (221515331/1250000000) (imul_nn (285643461/2500000000) (1144856053/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-125453319/2000000000) (125453319/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842157393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (221515331/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1278207307/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-117810961/500000000) := imul_px (-1278207307/5000000000) (-117810961/500000000) hp8 hc8 (by norm_num)
  have hi8 : (30841227/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (56591507/1250000000) := imul_nn (30841227/2500000000) (56591507/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (60167543/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1224689331/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3542258199/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (724255393/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15268513587915584339/512000000000000000) := imul_nn (1900049953250686839/64000000000000000) (15268513587915584339/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2458179/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4733/1024) (34883/524288) (by norm_num) hx9
  have hc9r : (-195573469/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59333579/2500000000) := cos_encl2 _ (4733/1024) (isub (-195573469/1250000000) (-59333579/2500000000) (imul_py (-225489807/2500000000) (-22499071/250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-165657131/2500000000) (165657131/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2003850281/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938592869/5000000000) := sin_encl2 _ (4733/1024) (iadd (-2003850281/2000000000) (-4938592869/5000000000) (imul_py (-9959240411/10000000000) (-2484299183/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-30005497/5000000000) (30005497/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-195573469/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-59333579/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2003850281/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938592869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-369980279/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-52398461/10000000000) := imul_px (-369980279/10000000000) (-52398461/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2369266553/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-68146137/312500000) := imul_px (-2369266553/10000000000) (-68146137/312500000) hp9 hs9 (by norm_num)
  have hS9 : (231695151/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2396980201/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (586495823/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (90334169/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (796464183666316749/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8000331905610912081/256000000000000000) := imul_nn (796464183666316749/25600000000000000) (8000331905610912081/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (195923/32768) (200493/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (3097/512) (2285/32768) (by norm_num) hx10
  have hc10r : (1192632239/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1236071227/1250000000) := cos_encl2 _ (3097/512) (isub (1192632239/1250000000) (1236071227/1250000000) (imul_nn (9702989567/10000000000) (9726638161/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_nx (-32386331/2000000000) (32386331/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-300044229/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102391719/625000000) := sin_encl2 _ (3097/512) (iadd (-300044229/1000000000) (-102391719/625000000) (imul_py (-2322177879/10000000000) (-463306383/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-678264411/10000000000) (678264411/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1192632239/1250000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1236071227/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-300044229/1000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-102391719/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (61227463/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (545536479/2500000000) := imul_nn (61227463/312500000) (545536479/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-132423657/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-84105527/2500000000) := imul_px (-132423657/2000000000) (-84105527/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2190973967/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4579126117/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (510873361/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (819236163/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1574074603/10000000000) (-171169841/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (690277717/1000000000) (5559445407/1250000000) hT hI10 (by norm_num)
  have e3 := icmul (61227463/31250000) (545536479/250000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (24921490727/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (16403085763/2500000000) := iadd (24921490727/10000000000) (16403085763/2500000000) (iadd (5328702567/10000000000) (10947720973/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2960382403/1000000000) (62149115991/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-45057989/400000000) (-6385917/400000000) hM hI10 (by norm_num)
  have f3 := icmul (-132423657/200000000) (-84105527/250000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (6625538607/2000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (34948374283/5000000000) := isub (6625538607/2000000000) (34948374283/5000000000) (isub (5952694391/2000000000) (15818891429/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-750112659/10000000000) (-61227463/1000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-224661131/250000000) (-568205113/1250000000) hT hi10 (by norm_num)
  have hY := iadd (-9736557899/10000000000) (-2578957767/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13236612157/5000000000) (5923332801/2000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (26282977/2500000000) (227603161/10000000000) hM hi10 (by norm_num)
  have hYI := isub (26245621153/10000000000) (29511532097/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-922213611603/5000000000) (-1827716217041/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42224121093/10000000000) (25447998047/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-3144382291/78125000) (-35810056657/1000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-673983393/2000000000) (-710256391/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-405850850213/10000000000) (-44940134919/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4136441299/5000000000) (5553124501/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (3843025891/625000000) (15265362373/1250000000) hw hi10 (by norm_num)
  have hZI := isub (-56925008193/5000000000) (-25191082627/5000000000) g3 g4 (by norm_num)
  have hPR2 : (964734323/400000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (4217788313/625000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17423176849/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (56354086613/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (964734323/400000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17423176849/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (21/32) (11/16) (6949/512) (231393/1048576) (964734323/400000000) (17423176849/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (6949/512) ≤ t) (h4 : t ≤ (13929/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6949/512) ≤ t ∧ t ≤ (13929/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (2408339878852294143/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4827423539015928393/512000000000000000) := imul_nn (2408339878852294143/256000000000000000) (4827423539015928393/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (409489/131072) (412271/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1605/512) (1391/131072) (by norm_num) hx2
  have hc2r : (-625030717/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999695867/2000000000) := cos_encl2 _ (1605/512) (isub (-625030717/625000000) (-1999695867/2000000000) (imul_py (-124997087/125000000) (-9999203847/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-22641/312500000) (22641/312500000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7571299/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (174392161/10000000000) := sin_encl2 _ (1605/512) (iadd (-7571299/2000000000) (174392161/10000000000) (imul_nn (6826591/1000000000) (17067439/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-21224481/2000000000) (21224481/2000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-625030717/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1999695867/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7571299/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (174392161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6484517847/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3172144343/5000000000) := imul_px (-6484517847/10000000000) (-3172144343/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-12273453/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (113079351/10000000000) := imul_px (-12273453/5000000000) (113079351/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3515482153/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1827855657/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-12273453/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (113079351/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (3817128396974109961/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15302570568870487071/1024000000000000000) := imul_nn (3817128396974109961/256000000000000000) (15302570568870487071/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2457999/1048576) (2493041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4835/2048) (17521/1048576) (by norm_num) hx3
  have hc3r : (-1444288333/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746311163/2500000000) := cos_encl2 _ (4835/2048) (isub (-1444288333/2000000000) (-1746311163/2500000000) (imul_py (-710383901/1000000000) (-7102847307/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-23520531/2000000000) (23520531/2000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (21620191/31250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (17892111/25000000) := sin_encl2 _ (4835/2048) (iadd (21620191/31250000) (17892111/25000000) (imul_nn (3518580747/5000000000) (3519072013/5000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-59350187/5000000000) (59350187/5000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1444288333/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1746311163/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (21620191/31250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (17892111/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3634320529/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1698402669/5000000000) := imul_px (-3634320529/10000000000) (-1698402669/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1682164823/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3601810793/10000000000) := imul_nn (1682164823/5000000000) (3601810793/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-14854797/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (32363247/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (166989137/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (116090317/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (4816679757707819571/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965484707802567231/51200000000000000) := imul_nn (4816679757707819571/256000000000000000) (965484707802567231/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6551825/1048576) (6596335/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1605/256) (22255/1048576) (by norm_num) hx4
  have hc4r : (9993917911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100019657/100000000) := cos_encl2 _ (1605/256) (isub (9993917911/10000000000) (100019657/100000000) (imul_nn (4998407881/5000000000) (9999067849/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_nx (-2897851/10000000000) (2897851/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-174378383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3785743/500000000) := sin_encl2 _ (1605/256) (iadd (-174378383/5000000000) (3785743/500000000) (imul_py (-13653633/1000000000) (-17063197/1250000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-53055109/2500000000) (53055109/2500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9993917911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (100019657/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-174378383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3785743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4023775827/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (525663763/1250000000) := imul_nn (4023775827/10000000000) (525663763/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-36658553/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (31834189/10000000000) := imul_px (-36658553/2500000000) (31834189/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3904937451/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (55802701/125000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (199571783/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3746724333/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (11183984053498077483/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2241786068230697571/102400000000000000) := imul_nn (11183984053498077483/512000000000000000) (2241786068230697571/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3139605/1048576) (3190763/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3091/1024) (25579/1048576) (by norm_num) hx5
  have hc5r : (-995434199/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618219539/625000000) := cos_encl2 _ (3091/1024) (isub (-995434199/1000000000) (-618219539/625000000) (imul_py (-4962201867/5000000000) (-15502267/15625000) pt36.1 hd5.1 (by norm_num)) (imul_px (-1871141/625000000) (1871141/625000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (984816277/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367343487/2500000000) := sin_encl2 _ (3091/1024) (iadd (984816277/10000000000) (367343487/2500000000) (imul_nn (1226912533/10000000000) (306819423/2500000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-1891377/78125000) (1891377/78125000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-995434199/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-618219539/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (984816277/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (367343487/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1820230971/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-688007899/2000000000) := imul_px (-1820230971/5000000000) (-688007899/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (342496341/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (107474707/2000000000) := imul_nn (342496341/10000000000) (107474707/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (264475509/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (204835317/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3535644869/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1071024467/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (12450936551659263829/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4991483529377994981/204800000000000000) := imul_nn (12450936551659263829/512000000000000000) (4991483529377994981/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (716739/131072) (723901/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11255/2048) (3581/131072) (by norm_num) hx6
  have hc6r : (171484557/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (906154113/1250000000) := cos_encl2 _ (11255/2048) (isub (171484557/250000000) (906154113/1250000000) (imul_nn (88162387/125000000) (220488257/312500000) pt39.1 hd6.1 (by norm_num)) (imul_nx (-4840217/250000000) (4840217/250000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7279243479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-689106723/1000000000) := sin_encl2 _ (11255/2048) (iadd (-7279243479/10000000000) (-689106723/1000000000) (imul_py (-442904859/625000000) (-1416766593/2000000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-38553147/2000000000) (38553147/2000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171484557/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (906154113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7279243479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-689106723/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1058261661/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2365634873/10000000000) := imul_nn (1058261661/5000000000) (2365634873/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1187714097/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-425259999/2000000000) := imul_px (-1187714097/5000000000) (-425259999/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2380998831/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1694905729/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (46408667/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2157797873/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (13522129625778879671/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6776145616550966379/256000000000000000) := imul_nn (13522129625778879671/512000000000000000) (6776145616550966379/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1339729/1048576) (1401519/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2677/2048) (30895/1048576) (by norm_num) hx7
  have hc7r : (2320643287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (722671233/2500000000) := cos_encl2 _ (2677/2048) (isub (2320643287/10000000000) (722671233/2500000000) (imul_nn (2605098483/10000000000) (325778717/1250000000) pt42.1 hd7.1 (by norm_num)) (imul_px (-71113799/2500000000) (71113799/2500000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9573426677/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9731195937/10000000000) := sin_encl2 _ (2677/2048) (iadd (9573426677/10000000000) (9731195937/10000000000) (imul_nn (4825108013/5000000000) (2413601647/2500000000) pt42.2 hd7.1 (by norm_num)) (imul_px (-76789349/10000000000) (76789349/10000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2320643287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (722671233/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9573426677/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9731195937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (323580679/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (856672233/10000000000) := imul_nn (323580679/5000000000) (856672233/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (667439051/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2883899681/10000000000) := imul_nn (667439051/2500000000) (2883899681/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3028160189/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4246483691/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3829972879/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2520848777/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (14450039273126683049/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28964541234070846383/1024000000000000000) := imul_nn (14450039273126683049/512000000000000000) (28964541234070846383/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (405011/131072) (413293/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6393/2048) (4141/131072) (by norm_num) hx8
  have hc8r : (-10004319541/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199733733/200000000) := cos_encl2 _ (6393/2048) (isub (-10004319541/10000000000) (-199733733/200000000) (imul_py (-4998998971/5000000000) (-9993008249/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-6321599/10000000000) (6321599/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-14484621/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (257981423/5000000000) := sin_encl2 _ (6393/2048) (iadd (-14484621/1250000000) (257981423/5000000000) (imul_nn (12499563/625000000) (20009287/1000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-39483747/1250000000) (39483747/1250000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10004319541/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-199733733/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-14484621/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (257981423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2727448181/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-510268057/2000000000) := imul_px (-2727448181/10000000000) (-510268057/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-31591197/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (17583179/1250000000) := imul_px (-31591197/10000000000) (17583179/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (37589001/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (847571703/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1899190841/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2591181493/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (3817128396975722129/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30605141137728619119/1024000000000000000) := imul_nn (3817128396975722129/128000000000000000) (30605141137728619119/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4915999/1048576) (4986081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4835/1024) (35041/1048576) (by norm_num) hx9
  have hc9r : (-241308737/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (42706833/1000000000) := cos_encl2 _ (4835/1024) (isub (-241308737/10000000000) (42706833/1000000000) (imul_nn (46426929/5000000000) (18581147/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_nx (-66832519/2000000000) (66832519/2000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5001336557/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995440123/5000000000) := sin_encl2 _ (4835/1024) (iadd (-5001336557/5000000000) (-4995440123/5000000000) (imul_py (-9999568417/10000000000) (-9993984943/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-3104697/10000000000) (3104697/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-241308737/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (42706833/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5001336557/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4995440123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-15279593/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (54083663/5000000000) := imul_px (-15279593/2500000000) (54083663/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1266732183/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2362554607/10000000000) := imul_px (-1266732183/5000000000) (-2362554607/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (59898409/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (450827683/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (316229329/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2819808379/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-27049661/400000000) (-10295039/1250000000) hM hS9 (by norm_num)
  have e2 := imul_nn (8583896903/5000000000) (306852429/80000000) hT hI9 (by norm_num)
  have e3 := icmul (-137516337/2500000000) (486752967/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (15941486933/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (39247699247/10000000000) := iadd (15941486933/10000000000) (39247699247/10000000000) (iadd (16491552281/10000000000) (38274193313/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3251828469/10000000000) (12264802337/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1057428143/10000000000) (-434815327/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-11400589647/5000000000) (-21262991463/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (24949635259/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (48388212111/10000000000) := isub (24949635259/10000000000) (48388212111/10000000000) (isub (921660949/2500000000) (25587032817/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-10140687/2500000000) (2291939/1000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-17230774001/5000000000) (-32065218679/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-138008443/40000000) (-32042299289/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-831365043/10000000000) (735675139/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (406064073/5000000000) (475024569/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-1781414181/10000000000) (164805533/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1852751626969/10000000000) (-368842475891/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (16965332031/5000000000) (42507934571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-5010179731/2500000000) (11323716317/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-10769233751/10000000000) (-8016304669/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-1232398107/400000000) (51678307/156250000) g1 g2 (by norm_num)
  have g3 := imul_px (-32475197/1250000000) (229898481/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (54463155667/1250000000) (234694011299/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-234823912087/5000000000) (-217622724187/5000000000) g3 g4 (by norm_num)
  have hPR2 : (31677359237/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (14132344701/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5067858307/2500000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (9049773751/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31677359237/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5067858307/2500000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (21/32) (13929/1024) (132791/524288) (31677359237/10000000000) (5067858307/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (13929/1024) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13929/1024) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (4827423539003253003/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (4827423539003253003/512000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3297941/1048576) (3320171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (11115/1048576) (by norm_num) hx2
  have hc2r : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998466283/5000000000) := cos_encl2 _ (6463/2048) (isub (-10000498089/10000000000) (-4998466283/5000000000) (imul_py (-1999799241/2000000000) (-199968689/200000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-375471/2500000000) (375471/2500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35687689/10000000000) := sin_encl2 _ (6463/2048) (iadd (-247676171/10000000000) (-35687689/10000000000) (imul_py (-141685911/10000000000) (-141677949/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-5299513/500000000) (5299513/500000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998466283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-35687689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3242261069/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3171653611/5000000000) := imul_px (-3242261069/5000000000) (-3171653611/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-160598163/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-22644743/10000000000) := imul_px (-160598163/10000000000) (-22644743/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1757738931/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1828346389/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-160598163/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-22644743/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (7651285284422561181/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (7651285284422561181/512000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2492757/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (17579/1048576) (by norm_num) hx3
  have hc3r : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3609282531/5000000000) := cos_encl2 _ (4903/2048) (isub (-1489508477/2000000000) (-3609282531/5000000000) (imul_py (-1466713801/2000000000) (-3666269221/5000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-5698669/500000000) (5698669/500000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6921383123/10000000000) := sin_encl2 _ (4903/2048) (iadd (3337269229/5000000000) (6921383123/10000000000) (imul_nn (6797483109/10000000000) (849804809/1250000000) pt52.2 hd3.1 (by norm_num)) (imul_nx (-122944651/10000000000) (122944651/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3609282531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6921383123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3748109787/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1755132537/5000000000) := imul_px (-3748109787/10000000000) (-1755132537/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (649142843/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1741655333/5000000000) := imul_nn (649142843/2000000000) (1741655333/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-9305277/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (18303463/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (771279013/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3460665923/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (9654847078012982991/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (9654847078012982991/512000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3723/524288) (25973/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (11125/524288) (by norm_num) hx4
  have hc4r : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (312562457/312500000) := cos_encl2 _ (29/1024) (isub (998773113/1000000000) (312562457/312500000) (imul_nn (4996869843/5000000000) (2498997517/2500000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-1502139/2500000000) (1502139/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (247636359/5000000000) := sin_encl2 _ (29/1024) (iadd (8874259/1250000000) (247636359/5000000000) (imul_nn (3538769/125000000) (28316527/1000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-26513431/1250000000) (26513431/1250000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (312562457/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (247636359/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (402128489/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4205323947/10000000000) := imul_nn (402128489/1000000000) (4205323947/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (223311/78125000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (52059151/2500000000) := imul_nn (223311/78125000) (52059151/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (757730593/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4351751651/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (155684993/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3668902527/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (22417860682281583143/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (22417860682281583143/1024000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3190695/1048576) (3242073/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (25689/1048576) (by norm_num) hx5
  have hc5r : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975660229/5000000000) := cos_encl2 _ (3141/1024) (isub (-4995320537/5000000000) (-4975660229/5000000000) (imul_py (-2493119283/2500000000) (-24923711/25000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-9081971/5000000000) (9081971/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (985732579/10000000000) := sin_encl2 _ (3141/1024) (iadd (496879849/10000000000) (985732579/10000000000) (imul_nn (185298741/2500000000) (92677183/1250000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-48863023/2000000000) (48863023/2000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4975660229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (985732579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3653737097/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1730419639/5000000000) := imul_px (-3653737097/10000000000) (-1730419639/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (675013/39062500) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (360498157/10000000000) := imul_nn (675013/39062500) (360498157/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (33728967/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (890912373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (821625797/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1007350171/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (24957417646864568409/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (24957417646864568409/1024000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2895349/524288) (2924043/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (14347/524288) (by norm_num) hx6
  have hc6r : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522466511/2000000000) := cos_encl2 _ (5683/1024) (isub (7243200179/10000000000) (1522466511/2000000000) (imul_nn (297055023/400000000) (7429157159/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-45793849/2500000000) (45793849/2500000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1622011637/2500000000) := sin_encl2 _ (5683/1024) (iadd (-3448573297/5000000000) (-1622011637/2500000000) (imul_py (-1673462427/2500000000) (-3345671717/5000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-101648443/5000000000) (101648443/5000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1522466511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1622011637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (139684609/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (155257801/625000000) := imul_nn (139684609/625000000) (155257801/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1125369451/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-31280381/156250000) := imul_px (-1125369451/5000000000) (-31280381/156250000) hp6 hs6 (by norm_num)
  have hS6 : (592467403/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3375037189/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (517882143/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (20274563/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp43 rp44 h1 h2
  have hx7r : (27104582466178445091/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (27104582466178445091/1024000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (350375/262144) (365913/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (7769/262144) (by norm_num) hx7
  have hc7r : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1160897693/5000000000) := cos_encl2 _ (1399/1024) (isub (1740536681/10000000000) (1160897693/5000000000) (imul_nn (1015359967/5000000000) (2031612133/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-290183253/10000000000) (290183253/10000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9851662651/10000000000) := sin_encl2 _ (1399/1024) (iadd (4863471693/5000000000) (9851662651/10000000000) (imul_nn (4893576511/5000000000) (1958290603/2000000000) pt56.2 hd7.1 (by norm_num)) (imul_px (-15052409/2500000000) (15052409/2500000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1160897693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9851662651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (242693069/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (688078323/10000000000) := imul_nn (242693069/5000000000) (688078323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (542513529/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (729900183/2500000000) := imul_nn (542513529/2000000000) (729900183/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (11421023/40000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (507889439/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3748331931/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (618382129/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp46 rp47 h1 h2
  have hx8r : (28964541234045412029/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (28964541234045412029/1024000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1653049/524288) (1686215/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (16583/524288) (by norm_num) hx8
  have hc8r : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994435807/2000000000) := cos_encl2 _ (3261/1024) (isub (-312636109/312500000) (-1994435807/2000000000) (imul_py (-4995383013/5000000000) (-9985768497/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-6794731/5000000000) (6794731/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113425823/10000000000) := sin_encl2 _ (3261/1024) (iadd (-149129571/2000000000) (-113425823/10000000000) (imul_py (-429644297/10000000000) (-429429381/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-158001779/5000000000) (158001779/5000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1994435807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-113425823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2727457981/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-636908491/2500000000) := imul_px (-2727457981/10000000000) (-636908491/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-10164189/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-5795473/2000000000) := imul_px (-10164189/500000000) (-5795473/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (127797769/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (378870387/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3545048151/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4918079667/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp49 rp50 h1 h2
  have hx9r : (7651285284425792709/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (7651285284425792709/256000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (623259/131072) (632037/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (4389/131072) (by norm_num) hx9
  have hc9r : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094998427/10000000000) := cos_encl2 _ (9807/2048) (isub (1333769/31250000) (1094998427/10000000000) (imul_nn (380344449/5000000000) (761115609/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_nx (-166941409/5000000000) (166941409/5000000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2484979177/2500000000) := sin_encl2 _ (9807/2048) (iadd (-9996479353/10000000000) (-2484979177/2500000000) (imul_py (-4985496541/5000000000) (-9965402979/10000000000) pt58.2 hd9.1 (by norm_num)) (imul_px (-25486271/10000000000) (25486271/10000000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094998427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2484979177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (10092731/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (138669907/5000000000) := imul_nn (10092731/1000000000) (138669907/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1265947809/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1175251601/5000000000) := imul_px (-1265947809/5000000000) (-1175251601/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (228725079/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (896410681/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1013152533/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (513515293/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp60 rp61 h1 h2
  have hx10r : (3207270776030102919/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (401801098727616681/12800000000000000) := imul_nn (3207270776030102919/102400000000000000) (401801098727616681/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (1622215/262144) (1640505/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (9145/262144) (by norm_num) hx10
  have hc10r : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500728457/2500000000) := cos_encl2 _ (12745/2048) (isub (9954974059/10000000000) (2500728457/2500000000) (imul_nn (4987953473/5000000000) (9981980941/10000000000) pt59.1 hd10.1 (by norm_num)) (imul_nx (-20932887/10000000000) (20932887/10000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-251456499/10000000000) := sin_encl2 _ (12745/2048) (iadd (-948272553/10000000000) (-251456499/10000000000) (imul_py (-60004709/1000000000) (-299840981/5000000000) pt59.2 hd10.1 (by norm_num)) (imul_px (-348225463/10000000000) (348225463/10000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9954974059/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2500728457/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-948272553/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-251456499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2196796609/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2372065943/10000000000) := imul_nn (2196796609/10000000000) (2372065943/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-11243549/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-27744863/5000000000) := imul_px (-11243549/500000000) (-27744863/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (303190211/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (832977461/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (788281553/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2512086739/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-78091637/500000000) (-20844327/250000000) hM hS10 (by norm_num)
  have e2 := imul_nn (1340328827/1250000000) (34246807497/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (2196796609/1000000000) (2372065943/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (15564381983/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (57133693847/10000000000) := iadd (15564381983/5000000000) (57133693847/10000000000) (iadd (2290199469/2500000000) (33413034417/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32993253507/10000000000) (56779127713/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-58877033/625000000) (-270971783/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (-11243549/50000000) (-27744863/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (676382451/200000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (59969870041/10000000000) := isub (676382451/200000000) (59969870041/10000000000) (isub (3326422529/1000000000) (57721160241/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-889524729/10000000000) (-377574417/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-766405977/2500000000) (-150960233/2000000000) hT hi10 (by norm_num)
  have hY := iadd (-3955148637/10000000000) (-1509949999/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14941005843/5000000000) (32337930239/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (19074593/10000000000) (42163309/5000000000) hM hi10 (by norm_num)
  have hYI := isub (7449421267/2500000000) (16159427823/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-930498352051/5000000000) (-231554890871/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (4250793457/1250000000) (42602539063/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-55180086273/1250000000) (-1627772797/40000000) hw hr10 (by norm_num)
  have g2 := imul_px (-958007471/10000000000) (-188700291/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-88479739531/2000000000) (-407131899541/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7470502921/10000000000) (3158001/3125000) hwi hr10 (by norm_num)
  have g4 := imul_nx (5139566979/5000000000) (41848415263/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-17188956171/5000000000) (-86765379/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28197083151/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (55718502337/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4343303031/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (22534790709/5000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28197083151/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4343303031/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (21/32) (1745/128) (3978507/16777216) (28197083151/10000000000) (4343303031/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6949/512) ≤ t) (h4 : t ≤ (13929/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6949/512) ≤ t ∧ t ≤ (13929/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2408339878852294143/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4827423539015928393/512000000000000000) := imul_nn (2408339878852294143/256000000000000000) (4827423539015928393/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (409489/131072) (412271/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (1605/512) (1391/131072) (by norm_num) hx2
  have hc2r : (-625030717/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999695867/2000000000) := cos_encl2 _ (1605/512) (isub (-625030717/625000000) (-1999695867/2000000000) (imul_py (-124997087/125000000) (-9999203847/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-22641/312500000) (22641/312500000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7571299/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (174392161/10000000000) := sin_encl2 _ (1605/512) (iadd (-7571299/2000000000) (174392161/10000000000) (imul_nn (6826591/1000000000) (17067439/2500000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-21224481/2000000000) (21224481/2000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-625030717/625000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1999695867/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7571299/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (174392161/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6345568419/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3104171709/5000000000) := imul_px (-6345568419/10000000000) (-3104171709/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-12010459/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (110656301/10000000000) := imul_px (-12010459/5000000000) (110656301/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3654431581/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1895828291/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-12010459/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (110656301/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3817128396974109961/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15302570568870487071/1024000000000000000) := imul_nn (3817128396974109961/256000000000000000) (15302570568870487071/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2457999/1048576) (2493041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4835/2048) (17521/1048576) (by norm_num) hx3
  have hc3r : (-1444288333/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1746311163/2500000000) := cos_encl2 _ (4835/2048) (isub (-1444288333/2000000000) (-1746311163/2500000000) (imul_py (-710383901/1000000000) (-7102847307/10000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-23520531/2000000000) (23520531/2000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (21620191/31250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (17892111/25000000) := sin_encl2 _ (4835/2048) (iadd (21620191/31250000) (17892111/25000000) (imul_nn (3518580747/5000000000) (3519072013/5000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-59350187/5000000000) (59350187/5000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1444288333/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1746311163/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (21620191/31250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (17892111/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-351166607/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-410270837/1250000000) := imul_px (-351166607/1000000000) (-410270837/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (203174189/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3480253503/10000000000) := imul_nn (203174189/625000000) (3480253503/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (142765511/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (254744943/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1613383053/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (897727451/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4816679757707819571/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965484707802567231/51200000000000000) := imul_nn (4816679757707819571/256000000000000000) (965484707802567231/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6551825/1048576) (6596335/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1605/256) (22255/1048576) (by norm_num) hx4
  have hc4r : (9993917911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (100019657/100000000) := cos_encl2 _ (1605/256) (isub (9993917911/10000000000) (100019657/100000000) (imul_nn (4998407881/5000000000) (9999067849/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_nx (-2897851/10000000000) (2897851/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-174378383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3785743/500000000) := sin_encl2 _ (1605/256) (iadd (-174378383/5000000000) (3785743/500000000) (imul_py (-13653633/1000000000) (-17063197/1250000000) pt33.2 hd4.1 (by norm_num)) (imul_px (-53055109/2500000000) (53055109/2500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9993917911/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (100019657/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-174378383/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3785743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1926590443/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4027019029/10000000000) := imul_nn (1926590443/5000000000) (4027019029/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-35104353/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (15242263/5000000000) := imul_px (-35104353/2500000000) (15242263/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3995946397/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (907301783/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1543174347/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (362139433/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11183984053498077483/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2241786068230697571/102400000000000000) := imul_nn (11183984053498077483/512000000000000000) (2241786068230697571/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3139605/1048576) (3190763/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3091/1024) (25579/1048576) (by norm_num) hx5
  have hc5r : (-995434199/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-618219539/625000000) := cos_encl2 _ (3091/1024) (isub (-995434199/1000000000) (-618219539/625000000) (imul_py (-4962201867/5000000000) (-15502267/15625000) pt36.1 hd5.1 (by norm_num)) (imul_px (-1871141/625000000) (1871141/625000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (984816277/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367343487/2500000000) := sin_encl2 _ (3091/1024) (iadd (984816277/10000000000) (367343487/2500000000) (imul_nn (1226912533/10000000000) (306819423/2500000000) pt36.2 hd5.1 (by norm_num)) (imul_nx (-1891377/78125000) (1891377/78125000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-995434199/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-618219539/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (984816277/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (367343487/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-432736633/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3271302261/10000000000) := imul_px (-432736633/1250000000) (-3271302261/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (40712071/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (25550737/500000000) := imul_nn (40712071/1250000000) (25550737/500000000) hp5 hs5 (by norm_num)
  have hS5 : (534053333/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (632603327/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1706022631/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (413240907/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12450936551659263829/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4991483529377994981/204800000000000000) := imul_nn (12450936551659263829/512000000000000000) (4991483529377994981/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (716739/131072) (723901/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11255/2048) (3581/131072) (by norm_num) hx6
  have hc6r : (171484557/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (906154113/1250000000) := cos_encl2 _ (11255/2048) (isub (171484557/250000000) (906154113/1250000000) (imul_nn (88162387/125000000) (220488257/312500000) pt39.1 hd6.1 (by norm_num)) (imul_nx (-4840217/250000000) (4840217/250000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7279243479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-689106723/1000000000) := sin_encl2 _ (11255/2048) (iadd (-7279243479/10000000000) (-689106723/1000000000) (imul_py (-442904859/625000000) (-1416766593/2000000000) pt39.2 hd6.1 (by norm_num)) (imul_px (-38553147/2000000000) (38553147/2000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171484557/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (906154113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7279243479/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-689106723/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1000635333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (559204339/2500000000) := imul_nn (1000635333/5000000000) (559204339/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1123038697/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1005257481/5000000000) := imul_px (-1123038697/5000000000) (-1005257481/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2535323999/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (350202401/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (291491967/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (530473527/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13522129625778879671/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6776145616550966379/256000000000000000) := imul_nn (13522129625778879671/512000000000000000) (6776145616550966379/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1339729/1048576) (1401519/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2677/2048) (30895/1048576) (by norm_num) hx7
  have hc7r : (2320643287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (722671233/2500000000) := cos_encl2 _ (2677/2048) (isub (2320643287/10000000000) (722671233/2500000000) (imul_nn (2605098483/10000000000) (325778717/1250000000) pt42.1 hd7.1 (by norm_num)) (imul_px (-71113799/2500000000) (71113799/2500000000) pt42.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9573426677/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9731195937/10000000000) := sin_encl2 _ (2677/2048) (iadd (9573426677/10000000000) (9731195937/10000000000) (imul_nn (4825108013/5000000000) (2413601647/2500000000) pt42.2 hd7.1 (by norm_num)) (imul_px (-76789349/10000000000) (76789349/10000000000) pt42.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2320643287/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (722671233/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9573426677/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9731195937/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (608980303/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (80613061/1000000000) := imul_nn (608980303/10000000000) (80613061/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (314030829/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2713756461/10000000000) := imul_nn (314030829/1250000000) (2713756461/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1572152151/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (215407731/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (7356429/20000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4835650569/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14450039273126683049/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28964541234070846383/1024000000000000000) := imul_nn (14450039273126683049/512000000000000000) (28964541234070846383/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (405011/131072) (413293/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (6393/2048) (4141/131072) (by norm_num) hx8
  have hc8r : (-10004319541/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199733733/200000000) := cos_encl2 _ (6393/2048) (isub (-10004319541/10000000000) (-199733733/200000000) (imul_py (-4998998971/5000000000) (-9993008249/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_px (-6321599/10000000000) (6321599/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-14484621/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (257981423/5000000000) := sin_encl2 _ (6393/2048) (iadd (-14484621/1250000000) (257981423/5000000000) (imul_nn (12499563/625000000) (20009287/1000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-39483747/1250000000) (39483747/1250000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10004319541/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-199733733/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-14484621/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (257981423/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-511169603/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2390819623/10000000000) := imul_px (-511169603/2000000000) (-2390819623/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-5920721/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (32953831/2500000000) := imul_px (-5920721/2000000000) (32953831/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (588456287/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1917334997/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (729722179/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4967465893/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3817128396975722129/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30605141137728619119/1024000000000000000) := imul_nn (3817128396975722129/128000000000000000) (30605141137728619119/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4915999/1048576) (4986081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (4835/1024) (35041/1048576) (by norm_num) hx9
  have hc9r : (-241308737/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (42706833/1000000000) := cos_encl2 _ (4835/1024) (isub (-241308737/10000000000) (42706833/1000000000) (imul_nn (46426929/5000000000) (18581147/2000000000) pt48.1 hd9.1 (by norm_num)) (imul_nx (-66832519/2000000000) (66832519/2000000000) pt48.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5001336557/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995440123/5000000000) := sin_encl2 _ (4835/1024) (iadd (-5001336557/5000000000) (-4995440123/5000000000) (imul_py (-9999568417/10000000000) (-9993984943/10000000000) pt48.2 hd9.1 (by norm_num)) (imul_px (-3104697/10000000000) (3104697/10000000000) pt48.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-241308737/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (42706833/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5001336557/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4995440123/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-57062619/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (100989453/10000000000) := imul_px (-57062619/10000000000) (100989453/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2365346261/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2205777757/10000000000) := imul_px (-2365346261/10000000000) (-2205777757/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (132848417/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (40366489/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (641632317/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (345211017/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-69379903/1000000000) (-166060521/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (17416808479/10000000000) (37565970749/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (-513563571/10000000000) (908905077/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (8104722939/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (7661763061/2000000000) := iadd (8104722939/5000000000) (7661763061/2000000000) (iadd (16723009449/10000000000) (9349977557/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7212216013/10000000000) (6863584293/2500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-949330297/10000000000) (-200510099/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-21288116349/10000000000) (-19851999813/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (3433154503/1250000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (24845891909/5000000000) := isub (3433154503/1250000000) (24845891909/5000000000) (isub (7613236211/10000000000) (28403667469/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-277721/80000000) (4903819/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-1005459841/312500000) (-29937401627/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-32209430037/10000000000) (-29917786351/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-97024563/1250000000) (68685649/500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (689305549/10000000000) (406543889/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-794642141/5000000000) (684407431/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1852653970719/10000000000) (-368822944641/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21206665039/5000000000) (10201904297/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-18709851111/10000000000) (10571728767/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-3016379523/2500000000) (-1169429751/1250000000) hwi hi9 (by norm_num)
  have hZ := iadd (-30775369203/10000000000) (1216290759/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-291073689/10000000000) (16098199/312500000) hwi hr9 (by norm_num)
  have g4 := imul_nx (20338536189/500000000) (438216814257/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-219253943973/5000000000) (-101563895353/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3088338193/1000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (13606198069/2500000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11531387043/5000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (23362400103/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3088338193/1000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11531387043/5000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (21/32) (11/16) (13929/1024) (991833/4194304) (3088338193/1000000000) (11531387043/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (13929/1024) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13929/1024) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4827423539003253003/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (4827423539003253003/512000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3297941/1048576) (3320171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (11115/1048576) (by norm_num) hx2
  have hc2r : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998466283/5000000000) := cos_encl2 _ (6463/2048) (isub (-10000498089/10000000000) (-4998466283/5000000000) (imul_py (-1999799241/2000000000) (-199968689/200000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-375471/2500000000) (375471/2500000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-35687689/10000000000) := sin_encl2 _ (6463/2048) (iadd (-247676171/10000000000) (-35687689/10000000000) (imul_py (-141685911/10000000000) (-141677949/10000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-5299513/500000000) (5299513/500000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000498089/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998466283/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-247676171/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-35687689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3172786309/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1241476597/2000000000) := imul_px (-3172786309/5000000000) (-1241476597/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-78578443/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2769939/1250000000) := imul_px (-78578443/5000000000) (-2769939/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1827213691/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (758523403/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-78578443/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2769939/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7651285284422561181/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (7651285284422561181/512000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2492757/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (17579/1048576) (by norm_num) hx3
  have hc3r : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3609282531/5000000000) := cos_encl2 _ (4903/2048) (isub (-1489508477/2000000000) (-3609282531/5000000000) (imul_py (-1466713801/2000000000) (-3666269221/5000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-5698669/500000000) (5698669/500000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6921383123/10000000000) := sin_encl2 _ (4903/2048) (iadd (3337269229/5000000000) (6921383123/10000000000) (imul_nn (6797483109/10000000000) (849804809/1250000000) pt52.2 hd3.1 (by norm_num)) (imul_nx (-122944651/10000000000) (122944651/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1489508477/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3609282531/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3337269229/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6921383123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1810807531/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-847949321/2500000000) := imul_px (-1810807531/5000000000) (-847949321/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3136174741/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (336575263/1000000000) := imul_nn (3136174741/10000000000) (336575263/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (205077/62500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (400819731/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (595803571/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1671796559/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9654847078012982991/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (9654847078012982991/512000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3723/524288) (25973/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (11125/524288) (by norm_num) hx4
  have hc4r : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (312562457/312500000) := cos_encl2 _ (29/1024) (isub (998773113/1000000000) (312562457/312500000) (imul_nn (4996869843/5000000000) (2498997517/2500000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-1502139/2500000000) (1502139/2500000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (247636359/5000000000) := sin_encl2 _ (29/1024) (iadd (8874259/1250000000) (247636359/5000000000) (imul_nn (3538769/125000000) (28316527/1000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-26513431/1250000000) (26513431/1250000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (998773113/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (312562457/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (8874259/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (247636359/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (962698889/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (805406457/2000000000) := imul_nn (962698889/2500000000) (805406457/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (27371947/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (199408069/10000000000) := imul_nn (27371947/10000000000) (199408069/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (970901969/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (276740751/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1503194901/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3543001187/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22417860682281583143/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (22417860682281583143/1024000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3190695/1048576) (3242073/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (25689/1048576) (by norm_num) hx5
  have hc5r : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4975660229/5000000000) := cos_encl2 _ (3141/1024) (isub (-4995320537/5000000000) (-4975660229/5000000000) (imul_py (-2493119283/2500000000) (-24923711/25000000) pt54.1 hd5.1 (by norm_num)) (imul_px (-9081971/5000000000) (9081971/5000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (985732579/10000000000) := sin_encl2 _ (3141/1024) (iadd (496879849/10000000000) (985732579/10000000000) (imul_nn (185298741/2500000000) (92677183/1250000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-48863023/2000000000) (48863023/2000000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4995320537/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4975660229/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (496879849/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (985732579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1737258529/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-658216359/2000000000) := imul_px (-1737258529/5000000000) (-658216359/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (164327159/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (68563061/2000000000) := imul_nn (164327159/10000000000) (68563061/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (204545409/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1136770221/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3170716961/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (971454123/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (24957417646864568409/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (24957417646864568409/1024000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2895349/524288) (2924043/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (14347/524288) (by norm_num) hx6
  have hc6r : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1522466511/2000000000) := cos_encl2 _ (5683/1024) (isub (7243200179/10000000000) (1522466511/2000000000) (imul_nn (297055023/400000000) (7429157159/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-45793849/2500000000) (45793849/2500000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1622011637/2500000000) := sin_encl2 _ (5683/1024) (iadd (-3448573297/5000000000) (-1622011637/2500000000) (imul_py (-1673462427/2500000000) (-3345671717/5000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-101648443/5000000000) (101648443/5000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (7243200179/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1522466511/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3448573297/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1622011637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (422650421/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1174427543/5000000000) := imul_nn (422650421/2000000000) (1174427543/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2128177893/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-946465491/5000000000) := imul_px (-2128177893/10000000000) (-946465491/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2522342923/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3485625307/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (260634767/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (199288551/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27104582466178445091/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (27104582466178445091/1024000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (350375/262144) (365913/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (7769/262144) (by norm_num) hx7
  have hc7r : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1160897693/5000000000) := cos_encl2 _ (1399/1024) (isub (1740536681/10000000000) (1160897693/5000000000) (imul_nn (1015359967/5000000000) (2031612133/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-290183253/10000000000) (290183253/10000000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9851662651/10000000000) := sin_encl2 _ (1399/1024) (iadd (4863471693/5000000000) (9851662651/10000000000) (imul_nn (4893576511/5000000000) (1958290603/2000000000) pt56.2 hd7.1 (by norm_num)) (imul_px (-15052409/2500000000) (15052409/2500000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1740536681/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1160897693/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4863471693/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9851662651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (228374727/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (647483339/10000000000) := imul_nn (228374727/5000000000) (647483339/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1276266147/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (549470247/2000000000) := imul_nn (1276266147/5000000000) (549470247/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2979092377/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2066554323/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1797535681/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (948047349/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (28964541234045412029/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (28964541234045412029/1024000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1653049/524288) (1686215/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (16583/524288) (by norm_num) hx8
  have hc8r : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1994435807/2000000000) := cos_encl2 _ (3261/1024) (isub (-312636109/312500000) (-1994435807/2000000000) (imul_py (-4995383013/5000000000) (-9985768497/10000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-6794731/5000000000) (6794731/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-113425823/10000000000) := sin_encl2 _ (3261/1024) (iadd (-149129571/2000000000) (-113425823/10000000000) (imul_py (-429644297/10000000000) (-429429381/10000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-158001779/5000000000) (158001779/5000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-312636109/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1994435807/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-149129571/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-113425823/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1277928599/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-238734649/1000000000) := imul_px (-1277928599/5000000000) (-238734649/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-7619759/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-27154219/10000000000) := imul_px (-7619759/400000000) (-27154219/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (423235179/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (436440539/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3404577387/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2356541263/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7651285284425792709/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (7651285284425792709/256000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (623259/131072) (632037/131072) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (4389/131072) (by norm_num) hx9
  have hc9r : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1094998427/10000000000) := cos_encl2 _ (9807/2048) (isub (1333769/31250000) (1094998427/10000000000) (imul_nn (380344449/5000000000) (761115609/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_nx (-166941409/5000000000) (166941409/5000000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2484979177/2500000000) := sin_encl2 _ (9807/2048) (iadd (-9996479353/10000000000) (-2484979177/2500000000) (imul_py (-4985496541/5000000000) (-9965402979/10000000000) pt58.2 hd9.1 (by norm_num)) (imul_px (-25486271/10000000000) (25486271/10000000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1333769/31250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1094998427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9996479353/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2484979177/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (94229871/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (258935827/10000000000) := imul_nn (94229871/10000000000) (258935827/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1181940807/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-274315759/1250000000) := imul_px (-1181940807/5000000000) (-274315759/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (10349301/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2004697983/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1040695773/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1259278227/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-172278733/2500000000) (-40426957/2500000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1769513113/1250000000) (34335007909/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (848068839/10000000000) (2330422443/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (14315058811/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (9125930631/2500000000) := iadd (14315058811/10000000000) (9125930631/2500000000) (iadd (3366747493/2500000000) (34173300081/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1759709639/2500000000) (13664835861/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-432876891/5000000000) (-325217429/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-10637467263/5000000000) (-2468841831/1250000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (27114790633/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (4947036003/1000000000) := isub (27114790633/10000000000) (4947036003/1000000000) (isub (1472811197/2000000000) (881107047/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-89009191/10000000000) (-14723417/5000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-251768397/78125000) (-14925563309/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-32315364007/10000000000) (-7470143363/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1281765501/10000000000) (176501179/500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (685789397/10000000000) (162516861/2000000000) hM hi9 (by norm_num)
  have hYI := isub (117295299/2500000000) (2844234183/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-465224761963/2500000000) (-926170735359/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4250793457/1000000000) (5235/1024) hT h2s (by norm_num)
  have g1 := imul_py (-1505791981/312500000) (-17454589783/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-755305191/625000000) (-2332119267/2500000000) hwi hi9 (by norm_num)
  have hZ := iadd (-3766889153/625000000) (-26783066851/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (400551719/10000000000) (1323758843/10000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (406501165173/10000000000) (439894504473/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-219746976377/5000000000) (-40517740633/1000000000) g3 g4 (by norm_num)
  have hPR2 : (7174321971/2500000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (52413413169/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (21623285089/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (45484126781/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7174321971/2500000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (21623285089/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (21/32) (11/16) (1745/128) (991833/4194304) (7174321971/2500000000) (21623285089/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp62 rp63 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (1198798048776814713/128000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3276389/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1589/512) (22117/1048576) (by norm_num) hx2
  have hc2r : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623906207/625000000) := cos_encl2 _ (1589/512) (isub (-10000781001/10000000000) (-623906207/625000000) (imul_py (-1249093947/1250000000) (-9990528737/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-321177/400000000) (321177/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (73931193/1250000000) := sin_encl2 _ (1589/512) (iadd (169822339/10000000000) (73931193/1250000000) (imul_nn (380593601/10000000000) (190339141/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105385631/5000000000) (105385631/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-623906207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (73931193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-620977557/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1213120269/2000000000) := imul_px (-620977557/1000000000) (-1213120269/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (51594023/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (367248211/10000000000) := imul_nn (51594023/5000000000) (367248211/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (379022443/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (786879731/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (51594023/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (367248211/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp64 rp65 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (1900049953249884351/128000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2458179/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4733/2048) (34883/1048576) (by norm_num) hx3
  have hc3r : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495297561/10000000000) := cos_encl2 _ (4733/2048) (isub (-6990255517/10000000000) (-6495297561/10000000000) (imul_py (-1348928521/2000000000) (-6740910473/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-15350807/625000000) (15350807/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901862287/2500000000) := sin_encl2 _ (4733/2048) (iadd (1788653851/2500000000) (1901862287/2500000000) (imul_nn (7378989573/10000000000) (7383074979/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-224374169/10000000000) (224374169/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6495297561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901862287/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1642261621/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2879838/9765625) := imul_px (-1642261621/5000000000) (-2879838/9765625) hp3 hc3 (by norm_num)
  have hi3 : (3248293449/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3574525063/10000000000) := imul_nn (3248293449/10000000000) (3574525063/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (126425297/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (985444543/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (670296299/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1970886637/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (2397596097555237861/128000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6552777/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1589/256) (44233/1048576) (by norm_num) hx4
  have hc4r : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001555251/5000000000) := cos_encl2 _ (1589/256) (isub (9930051507/10000000000) (5001555251/5000000000) (imul_nn (9962145199/10000000000) (997101681/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-8023423/2500000000) (8023423/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-339511643/10000000000) := sin_encl2 _ (1589/256) (iadd (-1181420839/10000000000) (-339511643/10000000000) (imul_py (-760804701/10000000000) (-760127781/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-210308069/5000000000) (210308069/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001555251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-339511643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (183311913/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (771345619/2000000000) := imul_nn (183311913/500000000) (771345619/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-455500211/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-6267493/500000000) := imul_px (-455500211/10000000000) (-6267493/500000000) hp4 hs4 (by norm_num)
  have hS4 : (521492431/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2421086319/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (723995321/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1908211707/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (5567045739106324653/256000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (759289/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (377/128) (12807/262144) (by norm_num) hx5
  have hc5r : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701005529/10000000000) := cos_encl2 _ (377/128) (isub (-9903265943/10000000000) (-9701005529/10000000000) (imul_py (-9807988149/10000000000) (-9796283323/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-47638897/5000000000) (47638897/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429390249/10000000000) := sin_encl2 _ (377/128) (iadd (1468727711/10000000000) (2429390249/10000000000) (imul_nn (486973821/2500000000) (487555669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-479167573/10000000000) (479167573/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701005529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2429390249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3275192249/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-190682953/625000000) := imul_px (-3275192249/10000000000) (-190682953/625000000) hp5 hc5 (by norm_num)
  have hi5 : (461908961/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (200861013/2500000000) := imul_nn (461908961/10000000000) (200861013/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (896747199/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (179124539/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (671578049/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2309933733/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp70 rp71 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (6197696004056611539/256000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (716821/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11089/2048) (7125/131072) (by norm_num) hx6
  have hc6r : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6873702053/10000000000) := cos_encl2 _ (11089/2048) (isub (6034147733/10000000000) (6873702053/10000000000) (imul_nn (3224576807/5000000000) (1614674043/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-415005881/10000000000) (415005881/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272106483/10000000000) := sin_encl2 _ (11089/2048) (iadd (-7985568391/10000000000) (-7272106483/10000000000) (imul_py (-7634477309/10000000000) (-1524639513/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-175545541/5000000000) (175545541/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6873702053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7272106483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (166463689/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (401090121/2000000000) := imul_nn (166463689/1000000000) (401090121/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1164922689/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2006151863/10000000000) := imul_px (-1164922689/5000000000) (-2006151863/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2561384089/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (759339199/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1028044867/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2613715603/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (6730903205579096961/256000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (608083/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (39/32) (30893/524288) (by norm_num) hx7
  have hc7r : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4001292263/10000000000) := cos_encl2 _ (39/32) (isub (2889108699/10000000000) (4001292263/10000000000) (imul_nn (860551861/2500000000) (1724096759/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-110619749/2000000000) (110619749/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (191797421/200000000) := sin_encl2 _ (39/32) (iadd (4583607471/5000000000) (191797421/200000000) (imul_nn (1171299417/1250000000) (293334083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_px (-101590197/5000000000) (101590197/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4001292263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (191797421/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (356713367/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (210003059/2000000000) := imul_nn (356713367/5000000000) (210003059/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1131860533/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2516564803/10000000000) := imul_nn (1131860533/5000000000) (2516564803/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3274810823/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (484671129/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3291765933/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2565140203/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp74 rp75 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (7192788292667318559/256000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107679/1048576) (3240097/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6199/2048) (66209/1048576) (by norm_num) hx8
  have hc8r : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842157393/10000000000) := cos_encl2 _ (6199/2048) (isub (-10006537371/10000000000) (-9842157393/10000000000) (imul_py (-620890567/625000000) (-2478611423/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-72288299/10000000000) (72288299/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (221515331/1250000000) := sin_encl2 _ (6199/2048) (iadd (515307249/10000000000) (221515331/1250000000) (imul_nn (285643461/2500000000) (1144856053/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-125453319/2000000000) (125453319/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842157393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (221515331/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1197787441/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2207974549/10000000000) := imul_px (-1197787441/5000000000) (-2207974549/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (2890081/250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (13257747/312500000) := imul_nn (2890081/250000000) (13257747/312500000) hp8 hs8 (by norm_num)
  have hS8 : (879235941/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2638736741/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3407369173/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (555452831/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (1900049953250686839/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15268513587915584339/512000000000000000) := imul_nn (1900049953250686839/64000000000000000) (15268513587915584339/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2388413/524288) (2458179/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4733/1024) (34883/524288) (by norm_num) hx9
  have hc9r : (-195573469/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59333579/2500000000) := cos_encl2 _ (4733/1024) (isub (-195573469/1250000000) (-59333579/2500000000) (imul_py (-225489807/2500000000) (-22499071/250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-165657131/2500000000) (165657131/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2003850281/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4938592869/5000000000) := sin_encl2 _ (4733/1024) (iadd (-2003850281/2000000000) (-4938592869/5000000000) (imul_py (-9959240411/10000000000) (-2484299183/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_nx (-30005497/5000000000) (30005497/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-195573469/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (-59333579/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2003850281/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4938592869/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-13817151/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (-48921347/10000000000) := imul_px (-13817151/400000000) (-48921347/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-276505563/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1017984337/5000000000) := imul_px (-276505563/1250000000) (-1017984337/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (266903583/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1294907697/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1195324669/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (879639909/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-809317311/10000000000) (-30026653/2000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (8075445371/5000000000) (23877412999/5000000000) hT hI9 (by norm_num)
  have e3 := icmul (-124354359/400000000) (-440292123/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (1529089307/1250000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (4716440061/1000000000) := iadd (1529089307/1250000000) (4716440061/1000000000) (iadd (15341573431/10000000000) (47604692733/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7212652293/10000000000) (2196853903/625000000) hT hS9 (by norm_num)
  have f2 := imul_py (-1099549887/10000000000) (-336185063/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-2488550067/1250000000) (-9161859033/5000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (12936277711/5000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (56157612871/10000000000) := isub (12936277711/5000000000) (56157612871/10000000000) (isub (1887209339/2500000000) (7249842467/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1719891/1250000000) (107946493/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-30022455583/10000000000) (-13754718053/5000000000) hT hi9 (by norm_num)
  have hY := iadd (-6001739291/2000000000) (-27401489613/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4688251089/10000000000) (-661011481/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (572616189/10000000000) (172815977/2500000000) hM hi9 (by norm_num)
  have hYI := isub (-5379514997/10000000000) (-123362767/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-922155017853/5000000000) (-1827599029541/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1583404541/312500000) (5937866211/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (894086063/1000000000) (15926943909/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-6567412159/5000000000) (-10316038539/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-524245461/1250000000) (53391737097/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-512777463/2500000000) (-49575861/2000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (372093437277/10000000000) (50996198477/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-102505174417/2500000000) (-186170658291/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3236828283/1250000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (2506524671/400000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4538576263/2000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (55399765587/10000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3236828283/1250000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4538576263/2000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (23/32) (6949/512) (14469/65536) (3236828283/1250000000) (4538576263/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

end RB2_G4x_c19
end EM

#print axioms EM.RB2_G4x_c19.tile0
#print axioms EM.RB2_G4x_c19.tile1
#print axioms EM.RB2_G4x_c19.tile2
#print axioms EM.RB2_G4x_c19.tile3
#print axioms EM.RB2_G4x_c19.tile4
#print axioms EM.RB2_G4x_c19.tile5
