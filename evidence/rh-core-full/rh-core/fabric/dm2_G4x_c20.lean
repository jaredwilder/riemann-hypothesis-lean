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
namespace RB2_G4x_c20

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

theorem pt0 : ((-1249093947/1250000000) ≤ Real.cos (1589/512) ∧ Real.cos (1589/512) ≤ (-399710063/400000000)) ∧ ((380678281/10000000000) ≤ Real.sin (1589/512) ∧ Real.sin (1589/512) ≤ (190339141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1348928521/2000000000) ≤ Real.cos (4733/2048) ∧ Real.cos (4733/2048) ≤ (-1686160651/2500000000)) ∧ ((3691537489/5000000000) ≤ Real.sin (4733/2048) ∧ Real.sin (4733/2048) ≤ (7383074979/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9971016809/10000000000) ≤ Real.cos (1589/256) ∧ Real.cos (1589/256) ≤ (997101681/1000000000)) ∧ ((-760804701/10000000000) ≤ Real.sin (1589/256) ∧ Real.sin (1589/256) ≤ (-7608047/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9807988149/10000000000) ≤ Real.cos (377/128) ∧ Real.cos (377/128) ≤ (-2451997037/2500000000)) ∧ ((78008907/400000000) ≤ Real.sin (377/128) ∧ Real.sin (377/128) ≤ (487555669/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((6458696171/10000000000) ≤ Real.cos (11089/2048) ∧ Real.cos (11089/2048) ≤ (1614674043/2500000000)) ∧ ((-7634477309/10000000000) ≤ Real.sin (11089/2048) ∧ Real.sin (11089/2048) ≤ (-1908619327/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((3448193517/10000000000) ≤ Real.cos (39/32) ∧ Real.cos (39/32) ≤ (1724096759/5000000000)) ∧ ((1877338131/2000000000) ≤ Real.sin (39/32) ∧ Real.sin (39/32) ≤ (293334083/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-620890567/625000000) ≤ Real.cos (6199/2048) ∧ Real.cos (6199/2048) ≤ (-9934249071/10000000000)) ∧ ((286214013/2500000000) ≤ Real.sin (6199/2048) ∧ Real.sin (6199/2048) ≤ (1144856053/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((-4999961679/5000000000) ≤ Real.cos (3221/1024) ∧ Real.cos (3221/1024) ≤ (-9999923357/10000000000)) ∧ ((-3915149/1000000000) ≤ Real.sin (3221/1024) ∧ Real.sin (3221/1024) ≤ (-39151489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-3609849451/5000000000) ≤ Real.cos (4869/2048) ∧ Real.cos (4869/2048) ≤ (-7219698901/10000000000)) ∧ ((6919244739/10000000000) ≤ Real.sin (4869/2048) ∧ Real.sin (4869/2048) ≤ (345962237/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((9999730473/10000000000) ≤ Real.cos (12883/2048) ∧ Real.cos (12883/2048) ≤ (4999865237/5000000000)) ∧ ((36709853/5000000000) ≤ Real.sin (12883/2048) ∧ Real.sin (12883/2048) ≤ (73419707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2487851509/2500000000) ≤ Real.cos (779/256) ∧ Real.cos (779/256) ≤ (-1990281207/2000000000)) ∧ ((61540063/625000000) ≤ Real.sin (779/256) ∧ Real.sin (779/256) ≤ (984641009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((7246733441/10000000000) ≤ Real.cos (11311/2048) ∧ Real.cos (11311/2048) ≤ (3623366721/5000000000)) ∧ ((-3445462757/5000000000) ≤ Real.sin (11311/2048) ∧ Real.sin (11311/2048) ≤ (-6890925513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((2322307859/10000000000) ≤ Real.cos (2737/2048) ∧ Real.cos (2737/2048) ≤ (116115393/500000000)) ∧ ((9726607127/10000000000) ≤ Real.sin (2737/2048) ∧ Real.sin (2737/2048) ≤ (1215825891/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9999368389/10000000000) ≤ Real.cos (6457/2048) ∧ Real.cos (6457/2048) ≤ (-2499842097/2500000000)) ∧ ((-112391411/10000000000) ≤ Real.sin (6457/2048) ∧ Real.sin (6457/2048) ≤ (-11239141/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((84962089/2000000000) ≤ Real.cos (4869/1024) ∧ Real.cos (4869/1024) ≤ (212405223/5000000000)) ∧ ((-999097273/1000000000) ≤ Real.sin (4869/1024) ∧ Real.sin (4869/1024) ≤ (-9990972729/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((9955184781/10000000000) ≤ Real.cos (6337/1024) ∧ Real.cos (6337/1024) ≤ (4977592391/5000000000)) ∧ ((-472836113/5000000000) ≤ Real.sin (6337/1024) ∧ Real.sin (6337/1024) ≤ (-37826889/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt50 : ((-312306803/312500000) ≤ Real.cos (3253/1024) ∧ Real.cos (3253/1024) ≤ (-1998763539/2000000000)) ∧ ((-351579119/10000000000) ≤ Real.sin (3253/1024) ∧ Real.sin (3253/1024) ≤ (-175789559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp51 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt53 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp54 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((7783938117/10000000000) ≤ Real.cos (5739/1024) ∧ Real.cos (5739/1024) ≤ (3891969059/5000000000)) ∧ ((-6277762929/10000000000) ≤ Real.sin (5739/1024) ∧ Real.sin (5739/1024) ≤ (-392360183/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((355271941/2500000000) ≤ Real.cos (9943/2048) ∧ Real.cos (9943/2048) ≤ (284217553/2000000000)) ∧ ((-9898510473/10000000000) ≤ Real.sin (9943/2048) ∧ Real.sin (9943/2048) ≤ (-1237313809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((399980857/400000000) ≤ Real.cos (1611/256) ∧ Real.cos (1611/256) ≤ (4999760713/5000000000)) ∧ ((97832867/10000000000) ≤ Real.sin (1611/256) ∧ Real.sin (1611/256) ≤ (24458217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((-450497357/500000000) ≤ Real.cos (7353/2048) ∧ Real.cos (7353/2048) ≤ (-9009947139/10000000000)) ∧ ((-4338300651/10000000000) ≤ Real.sin (7353/2048) ∧ Real.sin (7353/2048) ≤ (-86766013/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-221199497/2000000000) ≤ Real.cos (589/128) ∧ Real.cos (589/128) ≤ (-276499371/2500000000)) ∧ ((-9938650289/10000000000) ≤ Real.sin (589/128) ∧ Real.sin (589/128) ≤ (-621165643/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((7386517517/10000000000) ≤ Real.cos (11353/2048) ∧ Real.cos (11353/2048) ≤ (3693258759/5000000000)) ∧ ((-6740872271/10000000000) ≤ Real.sin (11353/2048) ∧ Real.sin (11353/2048) ≤ (-674087227/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((4950300159/5000000000) ≤ Real.cos (289/2048) ∧ Real.cos (289/2048) ≤ (9900600319/10000000000)) ∧ ((175806771/1250000000) ≤ Real.sin (289/2048) ∧ Real.sin (289/2048) ≤ (1406454169/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((1989594673/2000000000) ≤ Real.cos (209/2048) ∧ Real.cos (209/2048) ≤ (4973986683/5000000000)) ∧ ((1018737411/10000000000) ≤ Real.sin (209/2048) ∧ Real.sin (209/2048) ≤ (254684353/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-2499855519/2500000000) ≤ Real.cos (807/256) ∧ Real.cos (807/256) ≤ (-399976883/400000000)) ∧ ((-107508893/10000000000) ≤ Real.sin (807/256) ∧ Real.sin (807/256) ≤ (-26877223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((4015948991/5000000000) ≤ Real.cos (11561/2048) ∧ Real.cos (11561/2048) ≤ (8031897983/10000000000)) ∧ ((-5957232143/10000000000) ≤ Real.sin (11561/2048) ∧ Real.sin (11561/2048) ≤ (-2978616071/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((506917783/5000000000) ≤ Real.cos (3009/2048) ∧ Real.cos (3009/2048) ≤ (1013835567/10000000000)) ∧ ((4974237063/5000000000) ≤ Real.sin (3009/2048) ∧ Real.sin (3009/2048) ≤ (9948474127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((1912114053/10000000000) ≤ Real.cos (10045/2048) ∧ Real.cos (10045/2048) ≤ (956057027/5000000000)) ∧ ((-9815488773/10000000000) ≤ Real.sin (10045/2048) ∧ Real.sin (10045/2048) ≤ (-2453872193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((15984007/78125000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045952897/10000000000)) ∧ ((2447116629/2500000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (9788466517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-416194023/500000000) ≤ Real.cos (5231/2048) ∧ Real.cos (5231/2048) ≤ (-8323880459/10000000000)) ∧ ((5541932343/10000000000) ≤ Real.sin (5231/2048) ∧ Real.sin (5231/2048) ≤ (692741543/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-8742804353/10000000000) ≤ Real.cos (467/128) ∧ Real.cos (467/128) ≤ (-68303159/78125000)) ∧ ((-2427105893/5000000000) ≤ Real.sin (467/128) ∧ Real.sin (467/128) ≤ (-970842357/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3459/256) ≤ t) (h4 : t ≤ (6949/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3459/256) ≤ t ∧ t ≤ (6949/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1198798048776814713/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2408339878858617733/256000000000000000) := imul_nn (1198798048776814713/128000000000000000) (2408339878858617733/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3232155/1048576) (3276389/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1589/512) (22117/1048576) (by norm_num) hx2
  have hc2r : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-623906207/625000000) := cos_encl2 _ (1589/512) (isub (-10000781001/10000000000) (-623906207/625000000) (imul_py (-1249093947/1250000000) (-9990528737/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-321177/400000000) (321177/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (73931193/1250000000) := sin_encl2 _ (1589/512) (iadd (169822339/10000000000) (73931193/1250000000) (imul_nn (380593601/10000000000) (190339141/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105385631/5000000000) (105385631/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000781001/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-623906207/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (169822339/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (73931193/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6076712711/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-92744191/156250000) := imul_px (-6076712711/10000000000) (-92744191/156250000) hp2 hc2 (by norm_num)
  have hi2 : (100976943/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (359378829/10000000000) := imul_nn (100976943/10000000000) (359378829/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3923287289/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (63505809/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (100976943/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (359378829/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1900049953249884351/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7634256793960874051/512000000000000000) := imul_nn (1900049953249884351/128000000000000000) (7634256793960874051/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2388413/1048576) (2458179/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4733/2048) (34883/1048576) (by norm_num) hx3
  have hc3r : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6495297561/10000000000) := cos_encl2 _ (4733/2048) (isub (-6990255517/10000000000) (-6495297561/10000000000) (imul_py (-1348928521/2000000000) (-6740910473/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-15350807/625000000) (15350807/625000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1901862287/2500000000) := sin_encl2 _ (4733/2048) (iadd (1788653851/2500000000) (1901862287/2500000000) (imul_nn (7378989573/10000000000) (7383074979/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-224374169/10000000000) (224374169/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-6990255517/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-6495297561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1788653851/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1901862287/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-793418473/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2849429873/10000000000) := imul_px (-793418473/2500000000) (-2849429873/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (392333351/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3453888443/10000000000) := imul_nn (392333351/1250000000) (3453888443/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (749613397/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1214941903/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3239643751/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (476658409/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2397596097555237861/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (481667975771415011/25600000000000000) := imul_nn (2397596097555237861/128000000000000000) (481667975771415011/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6464311/1048576) (6552777/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (1589/256) (44233/1048576) (by norm_num) hx4
  have hc4r : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001555251/5000000000) := cos_encl2 _ (1589/256) (isub (9930051507/10000000000) (5001555251/5000000000) (imul_nn (9962145199/10000000000) (997101681/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-8023423/2500000000) (8023423/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-339511643/10000000000) := sin_encl2 _ (1589/256) (iadd (-1181420839/10000000000) (-339511643/10000000000) (imul_py (-760804701/10000000000) (-760127781/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-210308069/5000000000) (210308069/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9930051507/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (5001555251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1181420839/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-339511643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3510801839/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (230825943/625000000) := imul_nn (3510801839/10000000000) (230825943/625000000) hp4 hc4 (by norm_num)
  have hi4 : (-436188451/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-120035439/10000000000) := imul_px (-436188451/10000000000) (-120035439/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1065103809/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4908156991/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (28034553/100000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3693231833/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5567045739106324653/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1118398405351074551/51200000000000000) := imul_nn (5567045739106324653/256000000000000000) (1118398405351074551/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (759289/262144) (784903/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (377/128) (12807/262144) (by norm_num) hx5
  have hc5r : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9701005529/10000000000) := cos_encl2 _ (377/128) (isub (-9903265943/10000000000) (-9701005529/10000000000) (imul_py (-9807988149/10000000000) (-9796283323/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-47638897/5000000000) (47638897/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429390249/10000000000) := sin_encl2 _ (377/128) (iadd (1468727711/10000000000) (2429390249/10000000000) (imul_nn (486973821/2500000000) (487555669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-479167573/10000000000) (479167573/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9903265943/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9701005529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1468727711/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (2429390249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3114540287/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1450637841/5000000000) := imul_px (-3114540287/10000000000) (-1450637841/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (54906473/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (764034193/10000000000) := imul_nn (54906473/1250000000) (764034193/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1145874949/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2006881309/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (810676771/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2228633013/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6197696004056611539/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2490187310334387761/102400000000000000) := imul_nn (6197696004056611539/256000000000000000) (2490187310334387761/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (702571/131072) (716821/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (11089/2048) (7125/131072) (by norm_num) hx6
  have hc6r : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (6873702053/10000000000) := cos_encl2 _ (11089/2048) (isub (6034147733/10000000000) (6873702053/10000000000) (imul_nn (3224576807/5000000000) (1614674043/2500000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-415005881/10000000000) (415005881/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7272106483/10000000000) := sin_encl2 _ (11089/2048) (iadd (-7985568391/10000000000) (-7272106483/10000000000) (imul_py (-7634477309/10000000000) (-1524639513/2000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-175545541/5000000000) (175545541/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6034147733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (6873702053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-7985568391/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7272106483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (314798193/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (189624631/1000000000) := imul_nn (314798193/2000000000) (189624631/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1101488287/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-948454563/5000000000) := imul_px (-1101488287/5000000000) (-948454563/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1359932957/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3903127619/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (103973051/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (25603569/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6730903205579096961/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3380532406447890399/128000000000000000) := imul_nn (6730903205579096961/256000000000000000) (3380532406447890399/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (608083/524288) (669869/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (39/32) (30893/524288) (by norm_num) hx7
  have hc7r : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4001292263/10000000000) := cos_encl2 _ (39/32) (isub (2889108699/10000000000) (4001292263/10000000000) (imul_nn (860551861/2500000000) (1724096759/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-110619749/2000000000) (110619749/2000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (191797421/200000000) := sin_encl2 _ (39/32) (iadd (4583607471/5000000000) (191797421/200000000) (imul_nn (1171299417/1250000000) (293334083/312500000) pt15.2 hd7.1 (by norm_num)) (imul_px (-101590197/5000000000) (101590197/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (2889108699/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (4001292263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4583607471/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (191797421/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (83917027/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (988066777/10000000000) := imul_nn (83917027/1250000000) (988066777/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (426033357/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (473618639/2000000000) := imul_nn (426033357/2000000000) (473618639/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (339120213/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1222798599/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (633979459/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (985690019/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7192788292667318559/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14450039273139371923/512000000000000000) := imul_nn (7192788292667318559/256000000000000000) (14450039273139371923/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3107679/1048576) (3240097/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6199/2048) (66209/1048576) (by norm_num) hx8
  have hc8r : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9842157393/10000000000) := cos_encl2 _ (6199/2048) (isub (-10006537371/10000000000) (-9842157393/10000000000) (imul_py (-620890567/625000000) (-2478611423/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_px (-72288299/10000000000) (72288299/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (221515331/1250000000) := sin_encl2 _ (6199/2048) (iadd (515307249/10000000000) (221515331/1250000000) (imul_nn (285643461/2500000000) (1144856053/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-125453319/2000000000) (125453319/2000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10006537371/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9842157393/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (515307249/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (221515331/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-448970857/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-517264357/2500000000) := imul_px (-448970857/2000000000) (-517264357/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (108329937/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (79511163/2000000000) := imul_nn (108329937/10000000000) (79511163/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (229269569/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (352767121/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (102444601/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (532600591/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-793726023/10000000000) (-286586961/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (44294484357/10000000000) (72285966931/10000000000) hT hI8 (by norm_num)
  have e3 := icmul (-448970857/250000000) (-517264357/312500000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (12770962027/5000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (27723460273/5000000000) := iadd (12770962027/5000000000) (27723460273/5000000000) (iadd (21750379167/5000000000) (7199937997/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15489129671/10000000000) (478784907/125000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1497939163/10000000000) (-102444601/1250000000) hM hI8 (by norm_num)
  have f3 := icmul (108329937/1250000000) (79511163/250000000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (13128239959/10000000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (38934092227/10000000000) := isub (13128239959/10000000000) (38934092227/10000000000) (isub (16308686479/10000000000) (39800731723/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (517264357/10000000000) (157841317/2500000000) hM hr8 (by norm_num)
  have u2 := imul_nn (36593091/250000000) (2697866561/5000000000) hT hi8 (by norm_num)
  have hY := iadd (1980987997/10000000000) (602709839/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15233879323/5000000000) (-6989130511/2500000000) hT hr8 (by norm_num)
  have v2 := imul_py (-111812573/10000000000) (-6770621/2500000000) hM hi8 (by norm_num)
  have hYI := isub (-15220338081/5000000000) (-27844709471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-461043329239/2500000000) (-1827462310791/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (59113769531/10000000000) (6949/1024) hT h2s (by norm_num)
  have g1 := imul_nx (378112446853/10000000000) (206995018643/5000000000) hw hr8 (by norm_num)
  have g2 := imul_nn (160094773/2500000000) (2697866561/10000000000) hwi hi8 (by norm_num)
  have hZ := iadd (75750565189/2000000000) (416687903847/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-15233879323/10000000000) (-6115489197/5000000000) hwi hr8 (by norm_num)
  have g4 := imul_py (-73316182603/10000000000) (-19796887699/10000000000) hw hi8 (by norm_num)
  have hZI := isub (570376047/1250000000) (61085204209/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5294743359/2000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (58796925547/10000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (27098126031/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (54790734519/10000000000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5294743359/2000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (27098126031/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (23/32) (3/4) (6949/512) (940945/4194304) (5294743359/2000000000) (27098126031/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (6949/512) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6949/512) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp22 rp23 h1 h2
  have hx2r : (2408339878852294143/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (2408339878852294143/256000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1638081/524288) (1660223/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3221/1024) (11071/524288) (by norm_num) hx2
  have hc2r : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996867159/10000000000) := cos_encl2 _ (3221/1024) (isub (-10000750091/10000000000) (-9996867159/10000000000) (imul_py (-4999961679/5000000000) (-2499423473/2500000000) pt21.1 hd2.1 (by norm_num)) (imul_nx (-826733/10000000000) (826733/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (172018189/10000000000) := sin_encl2 _ (3221/1024) (iadd (-250312439/10000000000) (172018189/10000000000) (imul_py (-3915149/1000000000) (-978569/250000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-211160949/10000000000) (211160949/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9996867159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (172018189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6209756377/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6074331587/10000000000) := imul_px (-6209756377/10000000000) (-6074331587/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-155426269/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (106811093/10000000000) := imul_px (-155426269/10000000000) (106811093/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3790243623/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3925668413/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-155426269/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (106811093/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp25 rp26 h1 h2
  have hx3r : (3817128396974109961/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (3817128396974109961/256000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2457941/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4869/2048) (34987/1048576) (by norm_num) hx3
  have hc3r : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1396962223/2000000000) := cos_encl2 _ (4869/2048) (isub (-7450567829/10000000000) (-1396962223/2000000000) (imul_py (-3609849451/5000000000) (-3607840021/5000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-230868927/10000000000) (230868927/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3580069341/5000000000) := sin_encl2 _ (4869/2048) (iadd (6674499187/10000000000) (3580069341/5000000000) (imul_nn (6915393129/10000000000) (345962237/500000000) pt24.2 hd3.1 (by norm_num)) (imul_nx (-120446971/5000000000) (120446971/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1396962223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580069341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3500810971/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1585599987/5000000000) := imul_px (-3500810971/10000000000) (-1585599987/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1515157053/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1682173267/5000000000) := imul_nn (1515157053/5000000000) (1682173267/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (72358163/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (754468439/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2874887837/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3471157627/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp28 rp29 h1 h2
  have hx4r : (4816679757707819571/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (4816679757707819571/256000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3275925/524288) (3320171/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12883/2048) (22123/524288) (by norm_num) hx4
  have hc4r : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002828513/10000000000) := cos_encl2 _ (12883/2048) (isub (4993865023/5000000000) (10002828513/10000000000) (imul_nn (1998165617/2000000000) (4999865237/5000000000) pt27.1 hd4.1 (by norm_num)) (imul_px (-3098039/10000000000) (3098039/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (495371073/10000000000) := sin_encl2 _ (12883/2048) (iadd (-348597023/10000000000) (495371073/10000000000) (imul_nn (73354343/10000000000) (73419707/10000000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-210975683/5000000000) (210975683/5000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002828513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (495371073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (460941693/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3856619373/10000000000) := imul_nn (460941693/1250000000) (3856619373/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-33600647/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (95495873/5000000000) := imul_px (-33600647/2500000000) (95495873/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (994241549/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1152771953/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2740485249/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3662149373/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp31 rp32 h1 h2
  have hx5r : (11183984053498077483/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (11183984053498077483/512000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3139605/1048576) (3241963/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (779/256) (51179/1048576) (by norm_num) hx5
  have hc5r : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472873577/2500000000) := cos_encl2 _ (779/256) (isub (-9999464491/10000000000) (-2472873577/2500000000) (imul_py (-2487851509/2500000000) (-9939552763/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-9611691/2000000000) (9611691/2000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1470350209/10000000000) := sin_encl2 _ (779/256) (iadd (497758987/10000000000) (1470350209/10000000000) (imul_nn (983468187/10000000000) (984641009/10000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-1214273/25000000) (1214273/25000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2472873577/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1470350209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3307006879/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3110835203/10000000000) := imul_px (-3307006879/10000000000) (-3110835203/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (195679/12500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (243135933/5000000000) := imul_nn (195679/12500000) (243135933/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (669959317/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1500252609/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2897028449/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4148421239/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp34 rp35 h1 h2
  have hx6r : (12450936551659263829/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (12450936551659263829/512000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5734323/1048576) (5848141/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11311/2048) (56909/1048576) (by norm_num) hx6
  have hc6r : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7620722243/10000000000) := cos_encl2 _ (11311/2048) (isub (3431035969/5000000000) (7620722243/10000000000) (imul_nn (7236060739/10000000000) (3623366721/5000000000) pt33.1 hd6.1 (by norm_num)) (imul_nx (-373988801/10000000000) (373988801/10000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6487477391/10000000000) := sin_encl2 _ (11311/2048) (iadd (-3642112477/5000000000) (-6487477391/10000000000) (imul_py (-3445462757/5000000000) (-6880776831/10000000000) pt33.2 hd6.1 (by norm_num)) (imul_px (-4916243/125000000) (4916243/125000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7620722243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6487477391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (473258967/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (444679793/2000000000) := imul_nn (473258967/2500000000) (444679793/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-212522353/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-447424171/2500000000) := imul_px (-212522353/1000000000) (-447424171/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (512599037/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1861825787/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (771804919/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (471744911/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp37 rp38 h1 h2
  have hx7r : (13522129625778879671/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (13522129625778879671/512000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (83713/65536) (91455/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2737/2048) (3871/65536) (by norm_num) hx7
  have hc7r : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2896827151/10000000000) := cos_encl2 _ (2737/2048) (isub (1743737437/10000000000) (2896827151/10000000000) (imul_nn (289782091/1250000000) (116115393/500000000) pt36.1 hd7.1 (by norm_num)) (imul_px (-574519291/10000000000) (574519291/10000000000) pt36.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931889179/5000000000) := sin_encl2 _ (2737/2048) (iadd (2393117099/2500000000) (4931889179/5000000000) (imul_nn (4854819813/5000000000) (1215825891/1250000000) pt36.2 hd7.1 (by norm_num)) (imul_px (-13717123/1000000000) (13717123/1000000000) pt36.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2896827151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4931889179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (430592627/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (152036523/2000000000) := imul_nn (430592627/10000000000) (152036523/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2363792983/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2588443297/10000000000) := imul_nn (2363792983/10000000000) (2588443297/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (748396953/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4483834189/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1567798951/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1236791963/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp40 rp41 h1 h2
  have hx8r : (14450039273126683049/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (14450039273126683049/512000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3239851/1048576) (3372117/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6457/2048) (66133/1048576) (by norm_num) hx8
  have hc8r : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62327453/62500000) := cos_encl2 _ (6457/2048) (isub (-5003228421/5000000000) (-62327453/62500000) (imul_py (-9999368389/10000000000) (-9979480933/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_nx (-7088453/10000000000) (7088453/10000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (129621431/2500000000) := sin_encl2 _ (6457/2048) (iadd (-185761253/2500000000) (129621431/2500000000) (imul_py (-112391411/10000000000) (-112167877/10000000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-630653601/10000000000) (630653601/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-62327453/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (129621431/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2395555603/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-223719129/1000000000) := imul_px (-2395555603/10000000000) (-223719129/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-177885707/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (15515749/1250000000) := imul_px (-177885707/10000000000) (15515749/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (598032209/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2246642899/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (591542439/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1267823461/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp43 rp44 h1 h2
  have hx9r : (3817128396975722129/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (3817128396975722129/128000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2457941/524288) (2527915/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4869/1024) (34987/524288) (by norm_num) hx9
  have hc9r : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1091532101/10000000000) := cos_encl2 _ (4869/1024) (isub (-30357137/1250000000) (1091532101/10000000000) (imul_nn (423864559/10000000000) (212405223/5000000000) pt42.1 hd9.1 (by norm_num)) (imul_nx (-133344331/2000000000) (133344331/2000000000) pt42.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970189067/5000000000) := sin_encl2 _ (4869/1024) (iadd (-5009660677/5000000000) (-4970189067/5000000000) (imul_py (-999097273/1000000000) (-4984363379/5000000000) pt42.2 hd9.1 (by norm_num)) (imul_px (-1771789/625000000) (1771789/625000000) pt42.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1091532101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4970189067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-53617849/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (15061739/625000000) := imul_px (-53617849/10000000000) (15061739/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2212059947/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2048994423/10000000000) := imul_px (-2212059947/10000000000) (-2048994423/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (13610359/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2487630723/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (93206531/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (3022299421/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp46 rp47 h1 h2
  have hx10r : (1600066381120912139/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (401801098727616681/12800000000000000) := imul_nn (1600066381120912139/51200000000000000) (401801098727616681/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6415767/1048576) (6562409/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (6337/1024) (73321/1048576) (by norm_num) hx10
  have hc10r : (9864721743/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10021310303/10000000000) := cos_encl2 _ (6337/1024) (isub (9864721743/10000000000) (10021310303/10000000000) (imul_nn (310338977/312500000) (4977592391/5000000000) pt45.1 hd10.1 (by norm_num)) (imul_nx (-66125521/10000000000) (66125521/10000000000) pt45.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-1641782097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-247250461/10000000000) := sin_encl2 _ (6337/1024) (iadd (-1641782097/10000000000) (-247250461/10000000000) (imul_py (-472836113/5000000000) (-235840083/2500000000) pt45.2 hd10.1 (by norm_num)) (imul_px (-696109871/10000000000) (696109871/10000000000) pt45.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9864721743/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (10021310303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-1641782097/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-247250461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1885100711/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (128618923/625000000) := imul_nn (1885100711/10000000000) (128618923/625000000) hp10 hc10 (by norm_num)
  have hi10 : (-42143041/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-47248369/10000000000) := imul_px (-42143041/1250000000) (-47248369/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2429515071/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4545533491/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5106349/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (743762763/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-88779951/625000000) (-683301113/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (2772189/5000000) (4055831317/1000000000) hT hI10 (by norm_num)
  have e3 := icmul (1885100711/1000000000) (128618923/62500000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (11487452947/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (60454039737/10000000000) := iadd (11487452947/5000000000) (60454039737/10000000000) (iadd (128871837/312500000) (39875012057/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (32974023883/10000000000) (15492101449/2500000000) hT hS10 (by norm_num)
  have f2 := imul_py (-464851727/5000000000) (-28723213/2500000000) hM hI10 (by norm_num)
  have f3 := icmul (-42143041/125000000) (-47248369/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1342456017/400000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (6626955253/1000000000) := isub (1342456017/400000000) (6626955253/1000000000) (isub (6617783347/2000000000) (251592437/40000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-128618923/2000000000) (-265092287/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-459622541/1000000000) (-320633707/5000000000) hT hi10 (by norm_num)
  have hY := iadd (-209572801/400000000) (-292862997/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25585087579/10000000000) (1402750129/500000000) hT hr10 (by norm_num)
  have v2 := imul_nx (13288603/10000000000) (105357603/10000000000) hM hi10 (by norm_num)
  have hYI := isub (3184966247/1250000000) (28041713977/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-3634339571/19531250) (-368799507141/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (50895996093/10000000000) (465965271/78125000) hT h2s (by norm_num)
  have g1 := imul_py (-382930814107/10000000000) (-347612106563/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-2010848617/10000000000) (-3005941/125000000) hwi hi10 (by norm_num)
  have hZ := iadd (-96235415681/2500000000) (-347852581843/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4797203921/5000000000) (12274063629/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (21781469/25000000) (62735204987/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-10628159429/2000000000) (3561476029/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10176392349/5000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (12034985647/2000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19097703459/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (53559366509/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10176392349/5000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19097703459/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (23/32) (1745/128) (1722623/8388608) (10176392349/5000000000) (19097703459/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6949/512) ≤ t) (h4 : t ≤ (1745/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6949/512) ≤ t ∧ t ≤ (1745/128) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2408339878852294143/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (120954183007865533/12800000000000000) := imul_nn (2408339878852294143/256000000000000000) (120954183007865533/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1638081/524288) (1660223/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3221/1024) (11071/524288) (by norm_num) hx2
  have hc2r : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9996867159/10000000000) := cos_encl2 _ (3221/1024) (isub (-10000750091/10000000000) (-9996867159/10000000000) (imul_py (-4999961679/5000000000) (-2499423473/2500000000) pt21.1 hd2.1 (by norm_num)) (imul_nx (-826733/10000000000) (826733/10000000000) pt21.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (172018189/10000000000) := sin_encl2 _ (3221/1024) (iadd (-250312439/10000000000) (172018189/10000000000) (imul_py (-3915149/1000000000) (-978569/250000000) pt21.2 hd2.1 (by norm_num)) (imul_nx (-211160949/10000000000) (211160949/10000000000) pt21.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-10000750091/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9996867159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250312439/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (172018189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6076693929/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1188834279/2000000000) := imul_px (-6076693929/10000000000) (-1188834279/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-760479/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (104522349/10000000000) := imul_px (-760479/50000000) (104522349/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3923306071/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (811165721/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-760479/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (104522349/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3817128396974109961/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (383415688745480651/25600000000000000) := imul_nn (3817128396974109961/256000000000000000) (383415688745480651/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2457941/1048576) (2527915/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4869/2048) (34987/1048576) (by norm_num) hx3
  have hc3r : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1396962223/2000000000) := cos_encl2 _ (4869/2048) (isub (-7450567829/10000000000) (-1396962223/2000000000) (imul_py (-3609849451/5000000000) (-3607840021/5000000000) pt24.1 hd3.1 (by norm_num)) (imul_px (-230868927/10000000000) (230868927/10000000000) pt24.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3580069341/5000000000) := sin_encl2 _ (4869/2048) (iadd (6674499187/10000000000) (3580069341/5000000000) (imul_nn (6915393129/10000000000) (345962237/500000000) pt24.2 hd3.1 (by norm_num)) (imul_nx (-120446971/5000000000) (120446971/5000000000) pt24.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7450567829/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1396962223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6674499187/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3580069341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3382662127/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3064175161/10000000000) := imul_px (-3382662127/10000000000) (-3064175161/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2928044049/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (812700807/2500000000) := imul_nn (2928044049/10000000000) (812700807/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (67580493/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (247913361/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2775948249/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3355325577/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4816679757707819571/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24190836601557611/1280000000000000) := imul_nn (4816679757707819571/256000000000000000) (24190836601557611/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (3275925/524288) (3320171/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (12883/2048) (22123/524288) (by norm_num) hx4
  have hc4r : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10002828513/10000000000) := cos_encl2 _ (12883/2048) (isub (4993865023/5000000000) (10002828513/10000000000) (imul_nn (1998165617/2000000000) (4999865237/5000000000) pt27.1 hd4.1 (by norm_num)) (imul_px (-3098039/10000000000) (3098039/10000000000) pt27.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (495371073/10000000000) := sin_encl2 _ (12883/2048) (iadd (-348597023/10000000000) (495371073/10000000000) (imul_nn (73354343/10000000000) (73419707/10000000000) pt27.2 hd4.1 (by norm_num)) (imul_px (-210975683/5000000000) (210975683/5000000000) pt27.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4993865023/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10002828513/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-348597023/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (495371073/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3531194273/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (57704859/156250000) := imul_nn (3531194273/10000000000) (57704859/156250000) hp4 hc4 (by norm_num)
  have hi4 : (-25740869/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (182894303/10000000000) := imul_px (-25740869/2000000000) (182894303/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (4071838217/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (234238221/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (20681593/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (88455497/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11183984053498077483/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56169383143981151/2560000000000000) := imul_nn (11183984053498077483/512000000000000000) (56169383143981151/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3139605/1048576) (3241963/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (779/256) (51179/1048576) (by norm_num) hx5
  have hc5r : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2472873577/2500000000) := cos_encl2 _ (779/256) (isub (-9999464491/10000000000) (-2472873577/2500000000) (imul_py (-2487851509/2500000000) (-9939552763/10000000000) pt30.1 hd5.1 (by norm_num)) (imul_px (-9611691/2000000000) (9611691/2000000000) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1470350209/10000000000) := sin_encl2 _ (779/256) (iadd (497758987/10000000000) (1470350209/10000000000) (imul_nn (983468187/10000000000) (984641009/10000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-1214273/25000000) (1214273/25000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9999464491/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2472873577/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (497758987/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1470350209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3144794373/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1479122541/5000000000) := imul_px (-3144794373/10000000000) (-1479122541/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (37216143/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (46241967/1000000000) := imul_nn (37216143/2500000000) (46241967/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (231760961/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (863259669/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (699027119/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (80012791/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12450936551659263829/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (125064810952180361/5120000000000000) := imul_nn (12450936551659263829/512000000000000000) (125064810952180361/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5734323/1048576) (5848141/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11311/2048) (56909/1048576) (by norm_num) hx6
  have hc6r : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7620722243/10000000000) := cos_encl2 _ (11311/2048) (isub (3431035969/5000000000) (7620722243/10000000000) (imul_nn (7236060739/10000000000) (3623366721/5000000000) pt33.1 hd6.1 (by norm_num)) (imul_nx (-373988801/10000000000) (373988801/10000000000) pt33.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6487477391/10000000000) := sin_encl2 _ (11311/2048) (iadd (-3642112477/5000000000) (-6487477391/10000000000) (imul_py (-3445462757/5000000000) (-6880776831/10000000000) pt33.2 hd6.1 (by norm_num)) (imul_px (-4916243/125000000) (4916243/125000000) pt33.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3431035969/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7620722243/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3642112477/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6487477391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (894976367/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1051163283/5000000000) := imul_nn (894976367/5000000000) (1051163283/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2009497151/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1692240769/10000000000) := imul_px (-2009497151/10000000000) (-1692240769/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1358498289/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (239302869/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (31464453/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2308398781/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13522129625778879671/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (169780660505153799/6400000000000000) := imul_nn (13522129625778879671/512000000000000000) (169780660505153799/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (83713/65536) (91455/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2737/2048) (3871/65536) (by norm_num) hx7
  have hc7r : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2896827151/10000000000) := cos_encl2 _ (2737/2048) (isub (1743737437/10000000000) (2896827151/10000000000) (imul_nn (289782091/1250000000) (116115393/500000000) pt36.1 hd7.1 (by norm_num)) (imul_px (-574519291/10000000000) (574519291/10000000000) pt36.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4931889179/5000000000) := sin_encl2 _ (2737/2048) (iadd (2393117099/2500000000) (4931889179/5000000000) (imul_nn (4854819813/5000000000) (1215825891/1250000000) pt36.2 hd7.1 (by norm_num)) (imul_px (-13717123/1000000000) (13717123/1000000000) pt36.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1743737437/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2896827151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2393117099/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4931889179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (405188663/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (715333567/10000000000) := imul_nn (405188663/10000000000) (715333567/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (556083673/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2435731021/10000000000) := imul_nn (556083673/2500000000) (2435731021/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3122185241/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4544179471/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3010946017/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2372064901/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14450039273126683049/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (725725098046573723/25600000000000000) := imul_nn (14450039273126683049/512000000000000000) (725725098046573723/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3239851/1048576) (3372117/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6457/2048) (66133/1048576) (by norm_num) hx8
  have hc8r : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62327453/62500000) := cos_encl2 _ (6457/2048) (isub (-5003228421/5000000000) (-62327453/62500000) (imul_py (-9999368389/10000000000) (-9979480933/10000000000) pt39.1 hd8.1 (by norm_num)) (imul_nx (-7088453/10000000000) (7088453/10000000000) pt39.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (129621431/2500000000) := sin_encl2 _ (6457/2048) (iadd (-185761253/2500000000) (129621431/2500000000) (imul_py (-112391411/10000000000) (-112167877/10000000000) pt39.2 hd8.1 (by norm_num)) (imul_nx (-630653601/10000000000) (630653601/10000000000) pt39.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-5003228421/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-62327453/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-185761253/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (129621431/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-112241811/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-419287193/2000000000) := imul_px (-112241811/500000000) (-419287193/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-41673451/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (2326329/200000000) := imul_px (-41673451/2500000000) (2326329/200000000) hp8 hs8 (by norm_num)
  have hS8 : (877349021/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1223871753/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2844252213/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1215111563/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp48 rp49 h1 h2
  have hx9r : (3817128396975722129/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (766831377490651739/25600000000000000) := imul_nn (3817128396975722129/128000000000000000) (766831377490651739/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2457941/524288) (2527915/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (4869/1024) (34987/524288) (by norm_num) hx9
  have hc9r : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1091532101/10000000000) := cos_encl2 _ (4869/1024) (isub (-30357137/1250000000) (1091532101/10000000000) (imul_nn (423864559/10000000000) (212405223/5000000000) pt42.1 hd9.1 (by norm_num)) (imul_nx (-133344331/2000000000) (133344331/2000000000) pt42.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970189067/5000000000) := sin_encl2 _ (4869/1024) (iadd (-5009660677/5000000000) (-4970189067/5000000000) (imul_py (-999097273/1000000000) (-4984363379/5000000000) pt42.2 hd9.1 (by norm_num)) (imul_px (-1771789/625000000) (1771789/625000000) pt42.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-30357137/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1091532101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-5009660677/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4970189067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-25029911/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (224996111/10000000000) := imul_px (-25029911/5000000000) (224996111/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2065269851/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1913025049/10000000000) := imul_px (-2065269851/10000000000) (-1913025049/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (827289199/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2672739617/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (389491181/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2947421203/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-375854009/5000000000) (-206822299/10000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (5286277767/5000000000) (2009082031/500000000) hT hI9 (by norm_num)
  have e3 := icmul (-225269199/5000000000) (2024964999/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (4685154559/5000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1049994583/250000000) := iadd (4685154559/5000000000) (1049994583/250000000) (iadd (2455211879/2500000000) (39974818321/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11228188757/10000000000) (1821847903/500000000) hT hS9 (by norm_num)
  have f2 := imul_py (-414481107/5000000000) (-19474559/1000000000) hM hI9 (by norm_num)
  have f3 := icmul (-18587428659/10000000000) (-17217225441/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (7160039947/2500000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (55853348933/10000000000) := isub (7160039947/2500000000) (55853348933/10000000000) (isub (11422934347/10000000000) (18632960137/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-63280157/10000000000) (563173/400000000) hM hr9 (by norm_num)
  have u2 := imul_px (-28155436641/10000000000) (-1622755257/625000000) hT hi9 (by norm_num)
  have hY := iadd (-14109358399/5000000000) (-25950004787/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-85307021/1250000000) (613465959/2000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (239128131/5000000000) (290428573/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-631656657/5000000000) (2589073533/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-930322570801/5000000000) (-368772163391/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (59378662109/10000000000) (1745/256) hT h2s (by norm_num)
  have g1 := imul_nx (-20931896041/5000000000) (465717823/500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-14077718321/10000000000) (-11359286799/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-55941510403/10000000000) (-2044930339/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-85307021/2500000000) (766832449/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (35273519297/1000000000) (384273431437/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-384614659521/10000000000) (-43900191009/1250000000) g3 g4 (by norm_num)
  have hPR2 : (10913667281/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (56090207179/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (23784376173/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (5323313959/1000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10913667281/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (23784376173/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (23/32) (3/4) (1745/128) (1729133/8388608) (10913667281/5000000000) (23784376173/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt50.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt50.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt50.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt50.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7069330073/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-349378853/500000000) := imul_px (-7069330073/10000000000) (-349378853/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-161712031/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-171898159/10000000000) := imul_px (-161712031/5000000000) (-171898159/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2930669927/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (150621147/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-161712031/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-171898159/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp54 rp55 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt53.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt53.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt53.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt53.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1106407337/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2112309699/5000000000) := imul_px (-1106407337/2500000000) (-2112309699/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (227833449/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1927866717/5000000000) := imul_nn (227833449/625000000) (1927866717/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1494959421/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-606098229/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1660955561/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (147353411/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp57 rp58 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (974477381/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2497546019/5000000000) := imul_nn (974477381/2000000000) (2497546019/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (120109307/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (228494101/5000000000) := imul_nn (120109307/5000000000) (228494101/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (844356871/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (189144779/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (445266217/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (4140823477/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt59.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4473489717/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-544453321/1250000000) := imul_px (-4473489717/10000000000) (-544453321/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (1690767/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (111747339/5000000000) := imul_nn (1690767/5000000000) (111747339/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1096062233/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-143182747/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (356551127/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (872863631/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt62.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt62.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (755195959/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (811955687/2500000000) := imul_nn (755195959/2500000000) (811955687/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1324866901/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1203374551/5000000000) := imul_px (-1324866901/5000000000) (-1203374551/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1924721603/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (33438647/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (228944367/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1957569053/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp66 rp67 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (85155171/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (82564491/1250000000) := imul_nn (85155171/2000000000) (82564491/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1805037469/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (150228501/400000000) := imul_nn (1805037469/5000000000) (150228501/400000000) hp7 hs7 (by norm_num)
  have hS7 : (1175248729/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (416950961/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2262926203/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2856640789/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-440943209/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1695068951/5000000000) := imul_px (-440943209/1250000000) (-1695068951/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-121319131/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-254037381/10000000000) := imul_px (-121319131/2500000000) (-254037381/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-588524107/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-27265107/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2020287941/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5459244197/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp72 rp73 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt71.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt71.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt71.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt71.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (175526687/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (291906639/5000000000) := imul_nn (175526687/5000000000) (291906639/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3315314121/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3171096219/10000000000) := imul_px (-3315314121/10000000000) (-3171096219/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-20649871/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (66160383/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (725261761/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1144073989/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (609493423/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3163210687/10000000000) := imul_nn (609493423/2000000000) (3163210687/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-39882253/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (141620521/10000000000) := imul_px (-39882253/5000000000) (141620521/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (88858891/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3692493751/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (129099451/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2429768499/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt77.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (4028837/62500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (881969259/10000000000) := imul_nn (4028837/62500000) (881969259/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2777357379/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (588368079/2000000000) := imul_nn (2777357379/10000000000) (588368079/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (573217239/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (457446301/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1711427317/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2685804447/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp81 rp82 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt80.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt80.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt80.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt80.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-29683083/125000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-539240983/2500000000) := imul_px (-29683083/125000000) (-539240983/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (1581232601/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1819242299/10000000000) := imul_nn (1581232601/10000000000) (1819242299/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (98287911/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1208749539/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1000817447/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (7190851193/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13r : (895167325753749051/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3588620646025685813/102400000000000000) := imul_nn (895167325753749051/25600000000000000) (3588620646025685813/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (465497/131072) (475687/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7353/2048) (5095/131072) (by norm_num) hx13
  have hc13r : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8627444/9765625) := cos_encl2 _ (7353/2048) (isub (-286830767/312500000) (-8627444/9765625) (imul_py (-450497357/500000000) (-450157003/500000000) pt83.1 hd13.1 (by norm_num)) (imul_nx (-42159351/2500000000) (42159351/2500000000) pt83.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3984790483/10000000000) := sin_encl2 _ (7353/2048) (iadd (-4688533201/10000000000) (-3984790483/10000000000) (imul_py (-4338300651/10000000000) (-4335023033/10000000000) pt83.2 hd13.1 (by norm_num)) (imul_nx (-7004651/200000000) (7004651/200000000) pt83.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8627444/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3984790483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-254568269/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2353991039/10000000000) := imul_px (-254568269/1000000000) (-2353991039/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1300365841/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-265441119/2500000000) := imul_px (-1300365841/10000000000) (-265441119/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-410848627/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (63508039/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1851860697/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (6129086717/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp87 rp88 h1 h2
  have hx14r : (11512887600442471/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4615381387332447829/128000000000000000) := imul_nn (11512887600442471/320000000000000) (4615381387332447829/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4782951/1048576) (4867225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (589/128) (42137/1048576) (by norm_num) hx14
  have hc14r : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88215009/1250000000) := cos_encl2 _ (589/128) (isub (-188172737/1250000000) (-88215009/1250000000) (imul_py (-221199497/2000000000) (-1105104483/10000000000) pt86.1 hd14.1 (by norm_num)) (imul_nx (-399384411/10000000000) (399384411/10000000000) pt86.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494309059/500000000) := sin_encl2 _ (589/128) (iadd (-998309477/1000000000) (-494309059/500000000) (imul_py (-9938650289/10000000000) (-9930625661/10000000000) pt86.2 hd14.1 (by norm_num)) (imul_nx (-44444481/10000000000) (44444481/10000000000) pt86.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-88215009/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-494309059/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-100582613/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-90496129/5000000000) := imul_px (-100582613/2500000000) (-90496129/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-10422249/39062500) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-79233003/312500000) := imul_px (-10422249/39062500) (-79233003/312500000) hp14 hs14 (by norm_num)
  have hS14 : (-2456573587/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-117484219/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (20712513/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3593630621/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp90 rp91 h1 h2
  have hx15r : (945109520184343579/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (148001290482943469/4000000000000000) := imul_nn (945109520184343579/25600000000000000) (148001290482943469/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5769695/1048576) (5855777/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11353/2048) (43041/1048576) (by norm_num) hx15
  have hc15r : (1775900411/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (7663210751/10000000000) := cos_encl2 _ (11353/2048) (isub (1775900411/2500000000) (7663210751/10000000000) (imul_nn (7380294877/10000000000) (3693258759/5000000000) pt89.1 hd15.1 (by norm_num)) (imul_nx (-276693233/10000000000) (276693233/10000000000) pt89.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-7044067367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6431998447/10000000000) := sin_encl2 _ (11353/2048) (iadd (-7044067367/10000000000) (-6431998447/10000000000) (imul_py (-6740872271/10000000000) (-6735193543/10000000000) pt89.2 hd15.1 (by norm_num)) (imul_px (-37899387/1250000000) (37899387/1250000000) pt89.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1775900411/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (7663210751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-7044067367/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-6431998447/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (351630317/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (197863363/1000000000) := imul_nn (351630317/2000000000) (197863363/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-363754281/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1554618/9765625) := imul_px (-363754281/2000000000) (-1554618/9765625) hp15 hs15 (by norm_num)
  have hS15 : (-349211001/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1861149411/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-156629151/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (2001701789/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp93 rp94 h1 h2
  have hx16r : (483816732030677929/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9697822203217324479/256000000000000000) := imul_nn (483816732030677929/12800000000000000) (9697822203217324479/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (51939/524288) (96029/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (289/2048) (22045/524288) (by norm_num) hx16
  have hc16r : (4916355171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4979869101/5000000000) := cos_encl2 _ (289/2048) (isub (4916355171/5000000000) (4979869101/5000000000) (imul_nn (395673929/400000000) (9900600319/10000000000) pt92.1 hd16.1 (by norm_num)) (imul_px (-59137883/10000000000) (59137883/10000000000) pt92.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (988915369/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1822749667/10000000000) := sin_encl2 _ (289/2048) (iadd (988915369/10000000000) (1822749667/10000000000) (imul_nn (1405210867/10000000000) (1406454169/10000000000) pt92.2 hd16.1 (by norm_num)) (imul_px (-208147749/5000000000) (208147749/5000000000) pt92.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4916355171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4979869101/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (988915369/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1822749667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2353957589/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1244967869/5000000000) := imul_nn (2353957589/10000000000) (1244967869/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (29593377/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (91137527/2000000000) := imul_nn (29593377/1250000000) (91137527/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1655535587/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4351085149/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-546398739/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (153586839/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-87021703/400000000) (-801900049/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-116648327/156250000) (33575522883/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2353957589/625000000) (1244967869/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (28022285921/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (36306297321/5000000000) := iadd (28022285921/10000000000) (36306297321/5000000000) (iadd (-9641035503/10000000000) (16386811417/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5642401561/2500000000) (59449250313/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-153586839/1250000000) (27319937/1000000000) hM hI16 (by norm_num)
  have f3 := icmul (29593377/78125000) (91137527/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (7502702357/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (56889992769/10000000000) := isub (7502702357/5000000000) (56889992769/10000000000) (isub (11148203437/5000000000) (2427117801/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1244967869/10000000000) (-1140198207/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3227527679/10000000000) (3113049659/5000000000) hT hi16 (by norm_num)
  have hY := iadd (198255981/1000000000) (5085901111/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (32091062443/10000000000) (2126262873/625000000) hT hr16 (by norm_num)
  have v2 := imul_py (-113921909/5000000000) (-22934867/2000000000) hM hi16 (by norm_num)
  have hYI := isub (16102868389/5000000000) (17124024893/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-467344324589/2500000000) (-1860957641601/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1067428589/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-465462934299/10000000000) (-17522461453/400000000) hw hr16 (by norm_num)
  have g2 := imul_nn (0) (48641401/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-465462934299/10000000000) (-437866970721/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (1063131437/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-42592606001/5000000000) (-8811523371/2000000000) hw hi16 (by norm_num)
  have hZI := isub (8811523371/2000000000) (86248343439/10000000000) g3 g4 (by norm_num)
  have hPR2 : (720470289/312500000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (34670378799/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-75566137/400000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (41236334503/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (720470289/312500000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 16 σ t (1/2) (33/64) (13991/1024) (2097153/8388608) (720470289/312500000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt50.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt50.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt50.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt50.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3496589719/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-69123067/100000000) := imul_px (-3496589719/5000000000) (-69123067/100000000) hp2 hc2 (by norm_num)
  have hi2 : (-159970073/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-42511617/2500000000) := imul_px (-159970073/5000000000) (-42511617/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1503410281/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (30876933/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-159970073/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-42511617/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt53.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt53.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt53.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt53.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-870061611/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2076359623/5000000000) := imul_px (-870061611/2000000000) (-2076359623/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (447911757/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3790111393/10000000000) := imul_nn (447911757/1250000000) (3790111393/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1343487493/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-532512973/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (326335391/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (144802597/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4767981603/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2444028941/5000000000) := imul_nn (4767981603/10000000000) (2444028941/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (235071219/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (447195921/10000000000) := imul_nn (235071219/10000000000) (447195921/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (342449411/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (29867437/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3498425129/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2033630423/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt59.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt59.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt59.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt59.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4362395403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2123729509/5000000000) := imul_px (-4362395403/10000000000) (-2123729509/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3297557/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (54486107/2500000000) := imul_nn (3297557/10000000000) (54486107/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-937901293/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-212213541/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1750861343/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2142602637/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt62.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt62.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt62.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt62.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2937386061/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (315815719/1000000000) := imul_nn (2937386061/10000000000) (315815719/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2576580223/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2340303593/10000000000) := imul_px (-2576580223/10000000000) (-2340303593/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (62483899/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (683432527/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (925142463/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1944901681/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (413024981/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (320367663/5000000000) := imul_nn (413024981/10000000000) (320367663/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (875490657/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1821619727/5000000000) := imul_nn (875490657/2500000000) (1821619727/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2412509749/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1687232717/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4427105091/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1117628227/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt68.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt68.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt68.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt68.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1707386701/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-164087909/500000000) := imul_px (-1707386701/5000000000) (-164087909/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-58720337/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-24591603/1000000000) := imul_px (-58720337/1250000000) (-24591603/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1002263653/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (46353627/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (791468479/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1068445021/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt71.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt71.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt71.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt71.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (339205627/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (282055091/5000000000) := imul_nn (339205627/10000000000) (282055091/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-320342569/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3064074477/10000000000) := imul_px (-320342569/1000000000) (-3064074477/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-331529013/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (164204359/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (150783341/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (569537657/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (367471783/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3051427999/10000000000) := imul_nn (367471783/1250000000) (3051427999/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-76945759/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (34153971/2500000000) := imul_px (-76945759/10000000000) (34153971/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1138358119/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (741649087/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (338485473/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (150922907/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt77.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt77.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt77.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt77.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (124181783/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (424767959/5000000000) := imul_nn (124181783/2000000000) (424767959/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (668805739/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (283365781/1000000000) := imul_nn (668805739/2500000000) (283365781/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2897625153/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4557781353/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1676096951/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2624212161/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt80.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt80.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt80.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt80.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1142106821/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2074821251/10000000000) := imul_px (-1142106821/5000000000) (-2074821251/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (380253809/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (54686269/312500000) := imul_nn (380253809/2500000000) (54686269/312500000) hp12 hs12 (by norm_num)
  have hS12 : (613411511/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1241480051/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2436604569/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (699838493/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (895167325753749051/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3588620646025685813/102400000000000000) := imul_nn (895167325753749051/25600000000000000) (3588620646025685813/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (465497/131072) (475687/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7353/2048) (5095/131072) (by norm_num) hx13
  have hc13r : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8627444/9765625) := cos_encl2 _ (7353/2048) (isub (-286830767/312500000) (-8627444/9765625) (imul_py (-450497357/500000000) (-450157003/500000000) pt83.1 hd13.1 (by norm_num)) (imul_nx (-42159351/2500000000) (42159351/2500000000) pt83.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3984790483/10000000000) := sin_encl2 _ (7353/2048) (iadd (-4688533201/10000000000) (-3984790483/10000000000) (imul_py (-4338300651/10000000000) (-4335023033/10000000000) pt83.2 hd13.1 (by norm_num)) (imul_nx (-7004651/200000000) (7004651/200000000) pt83.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8627444/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3984790483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2445675867/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2261515097/10000000000) := imul_px (-2445675867/10000000000) (-2261515097/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1249281133/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-63753333/625000000) := imul_px (-1249281133/10000000000) (-63753333/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-458066089/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (44289001/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (724785601/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2989165801/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (11512887600442471/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4615381387332447829/128000000000000000) := imul_nn (11512887600442471/320000000000000) (4615381387332447829/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4782951/1048576) (4867225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (589/128) (42137/1048576) (by norm_num) hx14
  have hc14r : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88215009/1250000000) := cos_encl2 _ (589/128) (isub (-188172737/1250000000) (-88215009/1250000000) (imul_py (-221199497/2000000000) (-1105104483/10000000000) pt86.1 hd14.1 (by norm_num)) (imul_nx (-399384411/10000000000) (399384411/10000000000) pt86.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494309059/500000000) := sin_encl2 _ (589/128) (iadd (-998309477/1000000000) (-494309059/500000000) (imul_py (-9938650289/10000000000) (-9930625661/10000000000) pt86.2 hd14.1 (by norm_num)) (imul_nx (-44444481/10000000000) (44444481/10000000000) pt86.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-88215009/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-494309059/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-193038853/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-21710093/1250000000) := imul_px (-193038853/5000000000) (-21710093/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2560313983/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2433031699/10000000000) := imul_px (-2560313983/10000000000) (-2433031699/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1109171031/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (47764261/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (531807011/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3545299903/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-11567907/5000000000) (1074509437/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (7250025267/5000000000) (48439737249/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1351271971/2500000000) (-151970651/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2267956709/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4708271627/1000000000) := iadd (2267956709/2500000000) (4708271627/1000000000) (iadd (90480717/62500000) (24757123343/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3788674779/1250000000) (652607203/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1717254641/10000000000) (-31160567/625000000) hM hI14 (by norm_num)
  have f3 := icmul (-17922197881/5000000000) (-17031221893/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2125807313/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (19107128803/5000000000) := isub (2125807313/5000000000) (19107128803/5000000000) (isub (-745270729/250000000) (592465461/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (5088303/625000000) (187006389/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-34981789977/10000000000) (-33169064959/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-34900377129/10000000000) (-3298205857/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1318753219/2500000000) (-2367757017/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (142560451/1250000000) (620076043/5000000000) hM hi14 (by norm_num)
  have hYI := isub (-3257582481/5000000000) (-1122637/3200000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-233671551943/1250000000) (-465238189697/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2130126953/5000000000) (8539428711/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (32321165969/10000000000) (36086150693/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1093180937/5000000000) (-1036533279/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (6026960819/2000000000) (71135768107/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-65937661/2000000000) (-36996203/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (452775705247/10000000000) (59827254187/1250000000) hw hi14 (by norm_num)
  have hZI := isub (-478947721801/10000000000) (-452849697653/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12871114977/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (64956332027/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3154855641/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (38776306173/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12871114977/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3154855641/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (33/64) (17/32) (13991/1024) (268923/1048576) (12871114977/5000000000) (3154855641/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (28013/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (28013/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp51 rp52 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9708565984525321421/1024000000000000000) := imul_nn (4848911101600582437/512000000000000000) (9708565984525321421/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417717/131072) (419147/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (715/131072) (by norm_num) hx2
  have hc2r : (-9989873993/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1996837311/2000000000) := cos_encl2 _ (3269/1024) (isub (-9989873993/10000000000) (-1996837311/2000000000) (imul_py (-2496776143/2500000000) (-1248369497/1250000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-2769421/10000000000) (2769421/10000000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-281081539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-453195869/10000000000) := sin_encl2 _ (3269/1024) (iadd (-281081539/5000000000) (-453195869/10000000000) (imul_py (-507683251/10000000000) (-31729731/625000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-54479827/10000000000) (54479827/10000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9989873993/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1996837311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-281081539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-453195869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-706390931/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1396767157/2000000000) := imul_px (-706390931/1000000000) (-1396767157/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-397509419/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-39625731/1250000000) := imul_px (-397509419/10000000000) (-39625731/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (293609069/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (603232843/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-397509419/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-39625731/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp54 rp55 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30775426042484668987/2048000000000000000) := imul_nn (7685342265371243699/512000000000000000) (30775426042484668987/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2562301/1048576) (2580227/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (8963/1048576) (by norm_num) hx3
  have hc3r : (-7770369899/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915335419/2500000000) := cos_encl2 _ (2511/1024) (isub (-7770369899/10000000000) (-1915335419/2500000000) (imul_py (-771599673/1000000000) (-1543142969/2000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-54373169/10000000000) (54373169/10000000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6294897327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606759761/2500000000) := sin_encl2 _ (2511/1024) (iadd (6294897327/10000000000) (1606759761/2500000000) (imul_nn (795106499/1250000000) (6361084379/10000000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-13190933/2000000000) (13190933/2000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7770369899/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1915335419/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6294897327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606759761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2243113231/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-869599079/2000000000) := imul_px (-2243113231/5000000000) (-869599079/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (357250541/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (742130761/2000000000) := imul_nn (357250541/1000000000) (742130761/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-387533943/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-66591559/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3174995991/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3393647957/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp57 rp58 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1941713196903820507/102400000000000000) := imul_nn (9697822203207670689/512000000000000000) (1941713196903820507/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95945/1048576) (118071/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (209/2048) (11063/1048576) (by norm_num) hx4
  have hc4r : (4968335753/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1991744311/2000000000) := cos_encl2 _ (209/2048) (isub (4968335753/5000000000) (1991744311/2000000000) (imul_nn (1989483939/2000000000) (4973986683/5000000000) pt123.1 hd4.1 (by norm_num)) (imul_px (-10748189/10000000000) (10748189/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (228431157/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (224738699/2000000000) := sin_encl2 _ (209/2048) (iadd (228431157/2500000000) (224738699/2000000000) (imul_nn (1018680711/10000000000) (254684353/2500000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-104956083/10000000000) (104956083/10000000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4968335753/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1991744311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (228431157/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (224738699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1215468281/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (995872393/2000000000) := imul_nn (1215468281/2500000000) (995872393/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (111768141/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (280923441/5000000000) := imul_nn (111768141/2500000000) (280923441/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (413967169/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (729506157/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (724413711/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3955494839/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4508518424104137487/204800000000000000) := imul_nn (22517645832852439497/1024000000000000000) (4508518424104137487/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3292517/1048576) (3318427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (12955/1048576) (by norm_num) hx5
  have hc5r : (-10000750333/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199946613/200000000) := cos_encl2 _ (807/256) (isub (-10000750333/10000000000) (-199946613/200000000) (imul_py (-2499855519/2500000000) (-9998658907/10000000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-1328257/10000000000) (1328257/10000000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-231050261/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8020341/5000000000) := sin_encl2 _ (807/256) (iadd (-231050261/10000000000) (8020341/5000000000) (imul_py (-107508893/10000000000) (-53750343/5000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-15442671/1250000000) (15442671/1250000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10000750333/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-199946613/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-231050261/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8020341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4472473249/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4359909847/10000000000) := imul_px (-4472473249/10000000000) (-4359909847/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-103328859/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3586807/5000000000) := imul_px (-103328859/10000000000) (3586807/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1160735897/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-356189531/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (219921231/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3962668453/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp63 rp64 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10038511602302087257/409600000000000000) := imul_nn (25068506733956649911/1024000000000000000) (10038511602302087257/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1483377/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11561/2048) (3569/262144) (by norm_num) hx6
  have hc6r : (1987511983/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8113003641/10000000000) := cos_encl2 _ (11561/2048) (isub (1987511983/2500000000) (8113003641/10000000000) (imul_nn (803115359/1000000000) (8031897983/10000000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-40552829/5000000000) (40552829/5000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-303329183/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22841127/39062500) := sin_encl2 _ (11561/2048) (iadd (-303329183/500000000) (-22841127/39062500) (imul_py (-5957232143/10000000000) (-5956680029/10000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-109351517/10000000000) (109351517/10000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1987511983/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8113003641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-303329183/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-22841127/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (788997033/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (662424191/2000000000) := imul_nn (788997033/2500000000) (662424191/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1238336611/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-145078523/625000000) := imul_px (-1238336611/5000000000) (-145078523/625000000) hp6 hs6 (by norm_num)
  have hS6 : (399050447/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2599741893/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (521033237/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (328282417/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp66 rp67 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13627695251377860663/512000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (13627695251377860663/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (778087/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3009/2048) (7783/524288) (by norm_num) hx7
  have hc7r : (845742/9765625) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (232303923/2000000000) := cos_encl2 _ (3009/2048) (isub (845742/9765625) (232303923/2000000000) (imul_nn (63357741/625000000) (1013835567/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-9230253/625000000) (9230253/625000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4966163833/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963524409/10000000000) := sin_encl2 _ (3009/2048) (iadd (4966163833/5000000000) (9963524409/10000000000) (imul_nn (2486844487/2500000000) (9948474127/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_px (-7525141/5000000000) (7525141/5000000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (845742/9765625) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (232303923/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4966163833/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9963524409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (19845591/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (109753329/2500000000) := imul_nn (19845591/625000000) (109753329/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (728328323/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (941464919/2500000000) := imul_nn (728328323/2000000000) (941464919/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2312781691/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3038755209/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4683708089/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5407271761/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58251395907102205451/2048000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (58251395907102205451/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3437797/1048576) (3471131/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6747/2048) (16667/1048576) (by norm_num) hx8
  have hc8r : (-495381243/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9857977499/10000000000) := cos_encl2 _ (6747/2048) (isub (-495381243/500000000) (-9857977499/10000000000) (imul_py (-2470856359/2500000000) (-9882176923/10000000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-94529/39062500) (94529/39062500) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1679561611/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170647171/1250000000) := sin_encl2 _ (6747/2048) (iadd (-1679561611/10000000000) (-170647171/1250000000) (imul_py (-380616413/2500000000) (-1522273327/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-157095959/10000000000) (157095959/10000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-495381243/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9857977499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1679561611/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-170647171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3502875779/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-843474349/2500000000) := imul_px (-3502875779/10000000000) (-843474349/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-593814943/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-46723259/1000000000) := imul_px (-593814943/10000000000) (-46723259/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-148761761/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-335142187/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2044946573/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4940039171/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp72 rp73 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61550852084944490443/2048000000000000000) := imul_nn (7685342265374489611/256000000000000000) (61550852084944490443/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5160511/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10045/2048) (17471/1048576) (by norm_num) hx9
  have hc9r : (1748306461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037828117/5000000000) := cos_encl2 _ (10045/2048) (isub (1748306461/10000000000) (1037828117/5000000000) (imul_nn (1911848641/10000000000) (956057027/5000000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-8177109/500000000) (8177109/500000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9847347737/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782267367/10000000000) := sin_encl2 _ (10045/2048) (iadd (-9847347737/10000000000) (-9782267367/10000000000) (imul_py (-9815488773/10000000000) (-9814126331/10000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-7964741/2500000000) (7964741/2500000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748306461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1037828117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9847347737/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9782267367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (563100721/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (345942871/5000000000) := imul_nn (563100721/10000000000) (345942871/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3282450811/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-98459601/312500000) := imul_px (-3282450811/10000000000) (-98459601/312500000) hp9 hs9 (by norm_num)
  have hS9 : (-626993367/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71348711/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (161488467/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1789331939/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp75 rp76 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32251158105033599097/1024000000000000000) := imul_nn (3221546803606660201/102400000000000000) (32251158105033599097/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (83399/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (127/2048) (18375/1048576) (by norm_num) hx10
  have hc10r : (623024163/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (31223871/31250000) := cos_encl2 _ (127/2048) (isub (623024163/625000000) (31223871/31250000) (imul_nn (9979246433/10000000000) (1996155779/2000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-434393/400000000) (434393/400000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222361921/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (49663791/625000000) := sin_encl2 _ (127/2048) (iadd (222361921/5000000000) (49663791/625000000) (imul_nn (19363271/312500000) (309859913/5000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-17490083/1000000000) (17490083/1000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (623024163/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (31223871/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222361921/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (49663791/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (3040882631/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3159635059/10000000000) := imul_nn (3040882631/10000000000) (3159635059/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (135664181/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (15705077/625000000) := imul_nn (135664181/10000000000) (15705077/625000000) hp10 hs10 (by norm_num)
  have hS10 : (150868079/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1758189307/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (235776629/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2040613171/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp78 rp79 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67172240276925754419/2048000000000000000) := imul_nn (16774476380854449547/512000000000000000) (67172240276925754419/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (44121/32768) (45319/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (2795/2048) (599/32768) (by norm_num) hx11
  have hc11r : (1866677603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (139055397/625000000) := cos_encl2 _ (2795/2048) (isub (1866677603/10000000000) (139055397/625000000) (imul_nn (1022805529/5000000000) (2045952897/10000000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-35786691/2000000000) (35786691/2000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4874715491/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2456466649/2500000000) := sin_encl2 _ (2795/2048) (iadd (4874715491/5000000000) (2456466649/2500000000) (imul_nn (9786831061/10000000000) (9788466517/10000000000) pt130.2 hd11.1 (by norm_num)) (imul_px (-37400079/10000000000) (37400079/10000000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1866677603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (139055397/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4874715491/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2456466649/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (271063477/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (670828747/10000000000) := imul_nn (271063477/5000000000) (670828747/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2831463409/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (370326431/1250000000) := imul_nn (2831463409/10000000000) (370326431/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1478008109/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4187207361/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (150982797/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5003224619/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp81 rp82 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69609689980536259609/2048000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (69609689980536259609/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329181/524288) (1349091/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5231/2048) (9955/524288) (by norm_num) hx12
  have hc12r : (-8429108763/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8217151647/10000000000) := cos_encl2 _ (5231/2048) (isub (-8429108763/10000000000) (-8217151647/10000000000) (imul_py (-416194023/500000000) (-166447599/200000000) pt131.1 hd12.1 (by norm_num)) (imul_px (-105228303/10000000000) (105228303/10000000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5382882347/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142499583/250000000) := sin_encl2 _ (5231/2048) (iadd (5382882347/10000000000) (142499583/250000000) (imul_nn (5540933323/10000000000) (692741543/1250000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-4939093/312500000) (4939093/312500000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8429108763/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8217151647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5382882347/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (142499583/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2433275571/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2281750747/10000000000) := imul_px (-2433275571/10000000000) (-2281750747/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (747363341/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (822722221/5000000000) := imul_nn (747363341/5000000000) (822722221/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (522740647/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (952728307/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5269296607/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6648669061/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp84 rp85 h1 h2
  have hx13r : (35886206460231240609/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7185192635059505159/204800000000000000) := imul_nn (35886206460231240609/1024000000000000000) (7185192635059505159/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3805121/1048576) (3846207/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (467/128) (20543/1048576) (by norm_num) hx13
  have hc13r : (-4418952413/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4323013023/5000000000) := cos_encl2 _ (467/128) (isub (-4418952413/5000000000) (-4323013023/5000000000) (imul_py (-8742804353/10000000000) (-8741126519/10000000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-95100473/10000000000) (95100473/10000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1005098993/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681997033/10000000000) := sin_encl2 _ (467/128) (iadd (-1005098993/2000000000) (-4681997033/10000000000) (imul_py (-2427105893/5000000000) (-1213320053/2500000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-171283179/10000000000) (171283179/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4418952413/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4323013023/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1005098993/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4681997033/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1225597543/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2303770639/10000000000) := imul_px (-1225597543/5000000000) (-2303770639/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-139382227/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-249507629/2000000000) := imul_px (-139382227/1000000000) (-249507629/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1928454439/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-15932561/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3875474337/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1350282729/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (38586671/2000000000) (48211361/500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (10590187783/2000000000) (14775574253/2000000000) hT hI13 (by norm_num)
  have e3 := icmul (-15932768059/5000000000) (-29949018307/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2659792019/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (22446540089/5000000000) := iadd (2659792019/1250000000) (22446540089/5000000000) (iadd (5314387227/1000000000) (14968419697/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-65944573/25000000) (-5442198753/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1350282729/5000000000) (-1877182881/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-1811968951/1000000000) (-3243599177/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-4141325217/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (3075611243/2000000000) := isub (-4141325217/5000000000) (3075611243/2000000000) (isub (-24500646319/10000000000) (-548326659/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1115888903/10000000000) (1225597543/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-19065011353/10000000000) (-3409044177/2000000000) hT hi13 (by norm_num)
  have hY := iadd (-358982449/200000000) (-7909811671/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-33527992161/10000000000) (-1573830811/500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (9441817/156250000) (139382227/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-267382057/78125000) (-8020223127/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-93675793767/500000000) (-373844209671/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4274444581/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (4306256569/100000000) (229617645359/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-119156321/2000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (86005975059/2000000000) (229617645359/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-261937439/2500000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_nx (9327698237/400000000) (10445392601/400000000) hw hi13 (by norm_num)
  have hZI := isub (-262182564781/10000000000) (-9327698237/400000000) g3 g4 (by norm_num)
  have hPR2 : (31944749587/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (5681145737/1000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6077138353/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (7748921107/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31944749587/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6077138353/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (33/64) (28013/2048) (4653165/16777216) (31944749587/10000000000) (6077138353/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

end RB2_G4x_c20
end EM

#print axioms EM.RB2_G4x_c20.tile0
#print axioms EM.RB2_G4x_c20.tile1
#print axioms EM.RB2_G4x_c20.tile2
#print axioms EM.RB2_G4x_c20.tile3
#print axioms EM.RB2_G4x_c20.tile4
#print axioms EM.RB2_G4x_c20.tile5
