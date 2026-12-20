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
namespace RB2_G4x_c21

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

theorem pt0 : ((-399242993/400000000) ≤ Real.cos (205/64) ∧ Real.cos (205/64) ≤ (-1247634353/1250000000)) ∧ ((-122987049/2000000000) ≤ Real.sin (205/64) ∧ Real.sin (205/64) ≤ (-153733811/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-7823574627/10000000000) ≤ Real.cos (5057/2048) ∧ Real.cos (5057/2048) ≤ (-3911787313/5000000000)) ∧ ((3114148361/5000000000) ≤ Real.sin (5057/2048) ∧ Real.sin (5057/2048) ≤ (6228296723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9924392799/10000000000) ≤ Real.cos (63/512) ∧ Real.cos (63/512) ≤ (12405491/12500000)) ∧ ((1227366107/10000000000) ≤ Real.sin (63/512) ∧ Real.sin (63/512) ≤ (306841527/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-312306803/312500000) ≤ Real.cos (3253/1024) ∧ Real.cos (3253/1024) ≤ (-1998763539/2000000000)) ∧ ((-351579119/10000000000) ≤ Real.sin (3253/1024) ∧ Real.sin (3253/1024) ≤ (-175789559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((409448341/500000000) ≤ Real.cos (363/64) ∧ Real.cos (363/64) ≤ (8188966821/10000000000)) ∧ ((-5739409587/10000000000) ≤ Real.sin (363/64) ∧ Real.sin (363/64) ≤ (-2869704793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((144396599/2000000000) ≤ Real.cos (3069/2048) ∧ Real.cos (3069/2048) ≤ (180495749/2500000000)) ∧ ((4986951487/5000000000) ≤ Real.sin (3069/2048) ∧ Real.sin (3069/2048) ≤ (398956119/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2236905169/10000000000) ≤ Real.cos (10113/2048) ∧ Real.cos (10113/2048) ≤ (223690517/1000000000)) ∧ ((-4873301121/5000000000) ≤ Real.sin (10113/2048) ∧ Real.sin (10113/2048) ≤ (-9746602241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9953301581/10000000000) ≤ Real.cos (99/1024) ∧ Real.cos (99/1024) ≤ (4976650791/5000000000)) ∧ ((241322869/2500000000) ≤ Real.sin (99/1024) ∧ Real.sin (99/1024) ≤ (965291477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((1686196899/10000000000) ≤ Real.cos (1435/1024) ∧ Real.cos (1435/1024) ≤ (16861969/100000000)) ∧ ((4928405929/5000000000) ≤ Real.sin (1435/1024) ∧ Real.sin (1435/1024) ≤ (9856811859/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8526312483/10000000000) ≤ Real.cos (1327/512) ∧ Real.cos (1327/512) ≤ (-4263156241/5000000000)) ∧ ((2612565571/5000000000) ≤ Real.sin (1327/512) ∧ Real.sin (1327/512) ≤ (5225131143/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-8546565541/10000000000) ≤ Real.cos (59/16) ∧ Real.cos (59/16) ≤ (-427328277/500000000)) ∧ ((-5191937737/10000000000) ≤ Real.sin (59/16) ∧ Real.sin (59/16) ≤ (-648992217/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1989594673/2000000000) ≤ Real.cos (209/2048) ∧ Real.cos (209/2048) ≤ (4973986683/5000000000)) ∧ ((1018737411/10000000000) ≤ Real.sin (209/2048) ∧ Real.sin (209/2048) ≤ (254684353/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-2499855519/2500000000) ≤ Real.cos (807/256) ∧ Real.cos (807/256) ≤ (-399976883/400000000)) ∧ ((-107508893/10000000000) ≤ Real.sin (807/256) ∧ Real.sin (807/256) ≤ (-26877223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4015948991/5000000000) ≤ Real.cos (11561/2048) ∧ Real.cos (11561/2048) ≤ (8031897983/10000000000)) ∧ ((-5957232143/10000000000) ≤ Real.sin (11561/2048) ∧ Real.sin (11561/2048) ≤ (-2978616071/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((506917783/5000000000) ≤ Real.cos (3009/2048) ∧ Real.cos (3009/2048) ≤ (1013835567/10000000000)) ∧ ((4974237063/5000000000) ≤ Real.sin (3009/2048) ∧ Real.sin (3009/2048) ≤ (9948474127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-2470856359/2500000000) ≤ Real.cos (6747/2048) ∧ Real.cos (6747/2048) ≤ (-1976685087/2000000000)) ∧ ((-380616413/2500000000) ≤ Real.sin (6747/2048) ∧ Real.sin (6747/2048) ≤ (-1522465651/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((1912114053/10000000000) ≤ Real.cos (10045/2048) ∧ Real.cos (10045/2048) ≤ (956057027/5000000000)) ∧ ((-9815488773/10000000000) ≤ Real.sin (10045/2048) ∧ Real.sin (10045/2048) ≤ (-2453872193/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((4990389447/5000000000) ≤ Real.cos (127/2048) ∧ Real.cos (127/2048) ≤ (1996155779/2000000000)) ∧ ((24788793/400000000) ≤ Real.sin (127/2048) ∧ Real.sin (127/2048) ≤ (309859913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((15984007/78125000) ≤ Real.cos (2795/2048) ∧ Real.cos (2795/2048) ≤ (2045952897/10000000000)) ∧ ((2447116629/2500000000) ≤ Real.sin (2795/2048) ∧ Real.sin (2795/2048) ≤ (9788466517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-416194023/500000000) ≤ Real.cos (5231/2048) ∧ Real.cos (5231/2048) ≤ (-8323880459/10000000000)) ∧ ((5541932343/10000000000) ≤ Real.sin (5231/2048) ∧ Real.sin (5231/2048) ≤ (692741543/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((7783938117/10000000000) ≤ Real.cos (5739/1024) ∧ Real.cos (5739/1024) ≤ (3891969059/5000000000)) ∧ ((-6277762929/10000000000) ≤ Real.sin (5739/1024) ∧ Real.sin (5739/1024) ≤ (-392360183/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((355271941/2500000000) ≤ Real.cos (9943/2048) ∧ Real.cos (9943/2048) ≤ (284217553/2000000000)) ∧ ((-9898510473/10000000000) ≤ Real.sin (9943/2048) ∧ Real.sin (9943/2048) ≤ (-1237313809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((399980857/400000000) ≤ Real.cos (1611/256) ∧ Real.cos (1611/256) ≤ (4999760713/5000000000)) ∧ ((97832867/10000000000) ≤ Real.sin (1611/256) ∧ Real.sin (1611/256) ≤ (24458217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-450497357/500000000) ≤ Real.cos (7353/2048) ∧ Real.cos (7353/2048) ≤ (-9009947139/10000000000)) ∧ ((-4338300651/10000000000) ≤ Real.sin (7353/2048) ∧ Real.sin (7353/2048) ≤ (-86766013/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((-221199497/2000000000) ≤ Real.cos (589/128) ∧ Real.cos (589/128) ≤ (-276499371/2500000000)) ∧ ((-9938650289/10000000000) ≤ Real.sin (589/128) ∧ Real.sin (589/128) ≤ (-621165643/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-4992116857/5000000000) ≤ Real.cos (6549/2048) ∧ Real.cos (6549/2048) ≤ (-9984233713/10000000000)) ∧ ((-112263469/2000000000) ≤ Real.sin (6549/2048) ∧ Real.sin (6549/2048) ≤ (-17541167/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-7771605959/10000000000) ≤ Real.cos (315/128) ∧ Real.cos (315/128) ≤ (-3885802979/5000000000)) ∧ ((1258604637/2000000000) ≤ Real.sin (315/128) ∧ Real.sin (315/128) ≤ (3146511593/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((9937004537/10000000000) ≤ Real.cos (115/1024) ∧ Real.cos (115/1024) ≤ (4968502269/5000000000)) ∧ ((560343827/5000000000) ≤ Real.sin (115/1024) ∧ Real.sin (115/1024) ≤ (224137531/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((253518479/312500000) ≤ Real.cos (11589/2048) ∧ Real.cos (11589/2048) ≤ (8112591329/10000000000)) ∧ ((-730858463/1250000000) ≤ Real.sin (11589/2048) ∧ Real.sin (11589/2048) ≤ (-5846867703/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((173600481/2000000000) ≤ Real.cos (3039/2048) ∧ Real.cos (3039/2048) ≤ (434001203/5000000000)) ∧ ((1992451473/2000000000) ≤ Real.sin (3039/2048) ∧ Real.sin (3039/2048) ≤ (4981128683/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((518698881/2500000000) ≤ Real.cos (10079/2048) ∧ Real.cos (10079/2048) ≤ (82991821/400000000)) ∧ ((-9782393549/10000000000) ≤ Real.sin (10079/2048) ∧ Real.sin (10079/2048) ≤ (-2445598387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((934393109/5000000000) ≤ Real.cos (177/128) ∧ Real.cos (177/128) ≤ (1868786219/10000000000)) ∧ ((306994691/312500000) ≤ Real.sin (177/128) ∧ Real.sin (177/128) ≤ (9823830113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-2106974927/2500000000) ≤ Real.cos (2635/1024) ∧ Real.cos (2635/1024) ≤ (-8427899707/10000000000)) ∧ ((5382425709/10000000000) ≤ Real.sin (2635/1024) ∧ Real.sin (2635/1024) ≤ (538242571/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-2161583513/2500000000) ≤ Real.cos (939/256) ∧ Real.cos (939/256) ≤ (-8646334051/10000000000)) ∧ ((-502403299/1000000000) ≤ Real.sin (939/256) ∧ Real.sin (939/256) ≤ (-5024032989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-9607347/312500000) ≤ Real.cos (2397/512) ∧ Real.cos (2397/512) ≤ (-307435103/10000000000)) ∧ ((-4997636533/5000000000) ≤ Real.sin (2397/512) ∧ Real.sin (2397/512) ≤ (-1999054613/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((316560851/400000000) ≤ Real.cos (11521/2048) ∧ Real.cos (11521/2048) ≤ (1978505319/2500000000)) ∧ ((-6112958961/10000000000) ≤ Real.sin (11521/2048) ∧ Real.sin (11521/2048) ≤ (-76411987/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp147 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt149 : ((4873861573/5000000000) ≤ Real.cos (461/2048) ∧ Real.cos (461/2048) ≤ (9747723147/10000000000)) ∧ ((1116007779/5000000000) ≤ Real.sin (461/2048) ∧ Real.sin (461/2048) ≤ (2232015559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp150 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 35 64 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 34 64 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28013/2048) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28013/2048) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9708565984499829591/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (9708565984499829591/1024000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3353173/1048576) (3364267/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (205/64) (5547/1048576) (by norm_num) hx2
  have hc2r : (-2496081963/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977682139/10000000000) := cos_encl2 _ (205/64) (isub (-2496081963/2500000000) (-9977682139/10000000000) (imul_py (-399242993/400000000) (-4990467583/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3253027/10000000000) (3253027/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-133547089/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-562126439/10000000000) := sin_encl2 _ (205/64) (iadd (-133547089/2000000000) (-562126439/10000000000) (imul_py (-122987049/2000000000) (-614926639/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-264001/50000000) (264001/50000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2496081963/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977682139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-133547089/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-562126439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1411997519/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1744821503/2500000000) := imul_px (-1411997519/2000000000) (-1744821503/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-472160373/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-393201661/10000000000) := imul_px (-472160373/10000000000) (-393201661/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (588002481/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (755178497/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-472160373/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-393201661/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15387713021216828657/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (15387713021216828657/1024000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1290111/524288) (1299073/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5057/2048) (4481/524288) (by norm_num) hx3
  have hc3r : (-246150213/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7770056687/10000000000) := cos_encl2 _ (5057/2048) (isub (-246150213/312500000) (-7770056687/10000000000) (imul_py (-7823574627/10000000000) (-1955822219/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-53232189/10000000000) (53232189/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6161202481/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (157379087/250000000) := sin_encl2 _ (5057/2048) (iadd (6161202481/10000000000) (157379087/250000000) (imul_nn (3114034619/5000000000) (6228296723/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66866757/10000000000) (66866757/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-246150213/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7770056687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6161202481/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (157379087/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4547677863/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2204846887/5000000000) := imul_px (-4547677863/10000000000) (-2204846887/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1748315187/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3634515391/10000000000) := imul_nn (1748315187/5000000000) (3634515391/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-803832729/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-694489893/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3024470001/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (324131373/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19417131969012685227/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (19417131969012685227/1024000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (117949/1048576) (140099/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (63/512) (11075/1048576) (by norm_num) hx4
  have hc4r : (9910875871/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9937356171/10000000000) := cos_encl2 _ (63/512) (isub (9910875871/10000000000) (9937356171/10000000000) (imul_nn (4961919621/5000000000) (12405491/12500000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12963371/10000000000) (12963371/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (44899071/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (66609349/500000000) := sin_encl2 _ (63/512) (iadd (44899071/400000000) (66609349/500000000) (imul_nn (1227297647/10000000000) (306841527/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-13102609/1250000000) (13102609/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9910875871/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9937356171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (44899071/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (66609349/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1212312921/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4968679271/10000000000) := imul_nn (1212312921/2500000000) (4968679271/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (549212043/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (666093649/10000000000) := imul_nn (549212043/10000000000) (666093649/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1620793113/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (715939897/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (893420511/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3907407379/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45085184240990307171/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (45085184240990307171/2048000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (829543/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3253/1024) (3225/262144) (by norm_num) hx5
  have hc5r : (-9998142963/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199774723/200000000) := cos_encl2 _ (3253/1024) (isub (-9998142963/10000000000) (-199774723/200000000) (imul_py (-312306803/312500000) (-9993061417/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4325267/10000000000) (4325267/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474527049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-114302291/5000000000) := sin_encl2 _ (3253/1024) (iadd (-474527049/10000000000) (-114302291/5000000000) (imul_py (-351579119/10000000000) (-343313/9765625) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12294793/1000000000) (12294793/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9998142963/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-199774723/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474527049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-114302291/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2235653599/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2178080861/5000000000) := imul_px (-2235653599/5000000000) (-2178080861/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-212215031/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-99696149/10000000000) := imul_px (-212215031/10000000000) (-99696149/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-307430243/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-776462237/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3361467013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (380771123/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50192558011459340573/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (50192558011459340573/2048000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5932943/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (363/64) (14449/1048576) (by norm_num) hx6
  have hc6r : (1621820473/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8268053821/10000000000) := cos_encl2 _ (363/64) (isub (1621820473/2000000000) (8268053821/10000000000) (imul_nn (1637637873/2000000000) (8188966821/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-79087/10000000) (79087/10000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1463062651/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5626023673/10000000000) := sin_encl2 _ (363/64) (iadd (-1463062651/2500000000) (-5626023673/10000000000) (imul_py (-5739409587/10000000000) (-573886469/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112841017/10000000000) (112841017/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1621820473/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8268053821/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1463062651/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5626023673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1609564561/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3375419947/10000000000) := imul_nn (1609564561/5000000000) (3375419947/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-238917209/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1116701691/5000000000) := imul_px (-238917209/1000000000) (-1116701691/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (39788163/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (259895771/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (972294923/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (196788481/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54510781005460318927/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (54510781005460318927/2048000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (777917/524288) (793411/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3069/2048) (7747/524288) (by norm_num) hx7
  have hc7r : (287263747/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (869359679/10000000000) := cos_encl2 _ (3069/2048) (isub (287263747/5000000000) (869359679/10000000000) (imul_nn (721904177/10000000000) (180495749/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147376683/10000000000) (147376683/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9962145951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4992285581/5000000000) := sin_encl2 _ (3069/2048) (iadd (9962145951/10000000000) (4992285581/5000000000) (imul_nn (4986407069/5000000000) (398956119/400000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-10668187/10000000000) (10668187/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (287263747/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (869359679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9962145951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4992285581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (105323913/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (164293599/5000000000) := imul_nn (105323913/5000000000) (164293599/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (73051487/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (943453651/2500000000) := imul_nn (73051487/200000000) (943453651/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (275006997/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (731886227/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4624869273/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1337030613/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58251395907051053713/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (58251395907051053713/2048000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1735561/524288) (1752183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1703/512) (8311/524288) (by norm_num) hx8
  have hc8r : (-2464807309/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9799806967/10000000000) := cos_encl2 _ (1703/512) (isub (-2464807309/2500000000) (-9799806967/10000000000) (imul_py (-2457533911/2500000000) (-9828900559/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-3636699/1250000000) (3636699/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-248894531/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1679271531/10000000000) := sin_encl2 _ (1703/512) (iadd (-248894531/1250000000) (-1679271531/10000000000) (imul_py (-458832297/2500000000) (-1835098591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7791353/500000000) (7791353/500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2464807309/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9799806967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-248894531/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1679271531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-697153067/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-419248563/1250000000) := imul_px (-697153067/2000000000) (-419248563/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-87997541/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-71841433/1250000000) := imul_px (-87997541/1250000000) (-71841433/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1285709359/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-106610899/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (784177789/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1193347747/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15387713021223327673/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (15387713021223327673/512000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5160385/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10113/2048) (17471/1048576) (by norm_num) hx9
  have hc9r : (2074200257/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2399299587/10000000000) := cos_encl2 _ (10113/2048) (isub (2074200257/10000000000) (2399299587/10000000000) (imul_nn (1118297337/5000000000) (223690517/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-162394417/10000000000) (162394417/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-244596819/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426994711/2500000000) := sin_encl2 _ (10113/2048) (iadd (-244596819/250000000) (-2426994711/2500000000) (imul_py (-4873301121/5000000000) (-4872624681/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-18635259/5000000000) (18635259/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2074200257/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2399299587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-244596819/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2426994711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (334032873/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (799766911/10000000000) := imul_nn (334032873/5000000000) (799766911/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-815323119/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1563390061/5000000000) := imul_px (-815323119/2500000000) (-1563390061/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-617643613/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (74664663/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (659596469/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (823305433/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6450231621001599043/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (6450231621001599043/204800000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (82999/1048576) (119753/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (99/1024) (18377/1048576) (by norm_num) hx10
  have hc10r : (9934855623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994043793/2000000000) := cos_encl2 _ (99/1024) (isub (9934855623/10000000000) (1994043793/2000000000) (imul_nn (4975886503/5000000000) (4976650791/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16917383/10000000000) (16917383/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (790704923/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (227945957/2000000000) := sin_encl2 _ (99/1024) (iadd (790704923/10000000000) (227945957/2000000000) (imul_nn (965143231/10000000000) (965291477/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-43609577/2500000000) (43609577/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934855623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1994043793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (790704923/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (227945957/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (757663479/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (630572307/2000000000) := imul_nn (757663479/2500000000) (630572307/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (120603311/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (90103593/2500000000) := imul_nn (120603311/5000000000) (90103593/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2413010303/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (70523697/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (900803091/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1003512619/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33586120138437259321/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (33586120138437259321/1024000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (362549/262144) (372171/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1435/1024) (4811/262144) (by norm_num) hx11
  have hc11r : (1505015707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (466773531/2500000000) := cos_encl2 _ (1435/1024) (isub (1505015707/10000000000) (466773531/2500000000) (imul_nn (1685912931/10000000000) (16861969/100000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-22612153/1250000000) (22612153/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1964841191/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9887757803/10000000000) := sin_encl2 _ (1435/1024) (iadd (1964841191/2000000000) (9887757803/10000000000) (imul_nn (9855151899/10000000000) (9856811859/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-3868243/1250000000) (3868243/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1505015707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (466773531/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1964841191/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9887757803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (218545929/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (35184393/625000000) := imul_nn (218545929/5000000000) (35184393/625000000) hp11 hc11 (by norm_num)
  have hi11 : (570635963/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (745318089/2500000000) := imul_nn (570635963/2000000000) (745318089/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2850102161/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2044567569/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1876991453/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2494148797/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (69609689980484995819/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (69609689980484995819/2048000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1348885/524288) (1368811/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1327/512) (9963/524288) (by norm_num) hx12
  have hc12r : (-8625605203/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842548029/1000000000) := cos_encl2 _ (1327/512) (isub (-8625605203/10000000000) (-842548029/1000000000) (imul_py (-8526312483/10000000000) (-852477301/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1241159/125000000) (1241159/125000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5062162929/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (538715593/1000000000) := sin_encl2 _ (1327/512) (iadd (5062162929/10000000000) (538715593/1000000000) (imul_nn (1306046929/2500000000) (5225131143/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162024787/10000000000) (162024787/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8625605203/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-842548029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5062162929/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (538715593/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2489999241/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2339599751/10000000000) := imul_px (-2489999241/10000000000) (-2339599751/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1405668843/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1555138899/10000000000) := imul_nn (1405668843/10000000000) (1555138899/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (9002573/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1749535387/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5159651749/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6543436493/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (71851926350543759787/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1798285994516909673/51200000000000000) := imul_nn (71851926350543759787/2048000000000000000) (1798285994516909673/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (961549/262144) (971763/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (59/16) (5107/262144) (by norm_num) hx13
  have hc13r : (-4323856551/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4221898059/5000000000) := cos_encl2 _ (59/16) (isub (-4323856551/5000000000) (-4221898059/5000000000) (imul_py (-8546565541/10000000000) (-8544943679/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-101147561/10000000000) (101147561/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1339609753/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024451199/10000000000) := sin_encl2 _ (59/16) (iadd (-1339609753/2500000000) (-5024451199/10000000000) (imul_py (-5191937737/10000000000) (-2595476237/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-6660051/400000000) (6660051/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4323856551/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4221898059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1339609753/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5024451199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-479689073/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-224988561/1000000000) := imul_px (-479689073/2000000000) (-224988561/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-46442637/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1338786523/10000000000) := imul_px (-46442637/312500000) (-1338786523/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-407668489/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-500350223/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (734697473/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (520464997/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (242357139/10000000000) (1019171223/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (50246778103/10000000000) (71269142461/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6235957949/2000000000) (-2924851293/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (19309345497/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (21519900377/5000000000) := iadd (19309345497/10000000000) (21519900377/5000000000) (iadd (25244567621/5000000000) (18072078421/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-27911755629/10000000000) (-1710975439/2500000000) hT hS13 (by norm_num)
  have f2 := imul_py (-520464997/2000000000) (-889672721/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-603754281/312500000) (-17404224799/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2182046347/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (15078560221/10000000000) := isub (-2182046347/2500000000) (15078560221/10000000000) (isub (-26132410187/10000000000) (-4241576771/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (544894171/5000000000) (1199222683/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-20350583001/10000000000) (-366244403/200000000) hT hi13 (by norm_num)
  have hY := iadd (-19260794659/10000000000) (-17112997467/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1313710973/400000000) (-7693609081/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (324237361/5000000000) (46442637/625000000) hM hi13 (by norm_num)
  have hYI := isub (-33585856517/10000000000) (-15711455523/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-187765903473/1000000000) (-1873359625339/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (855834961/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (21074224317/500000000) (45034626089/1000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-635955719/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (420848530621/10000000000) (45034626089/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-513168349/5000000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_nx (250802861913/10000000000) (545021481/19531250) hw hi13 (by norm_num)
  have hZI := isub (-28007733497/1000000000) (-250802861913/10000000000) g3 g4 (by norm_num)
  have hPR2 : (30563591221/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (5555703309/1000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5187902603/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (30263777827/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30563591221/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5187902603/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (33/64) (7011/512) (4653165/16777216) (30563591221/10000000000) (5187902603/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (28013/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (28013/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9708565984525321421/1024000000000000000) := imul_nn (4848911101600582437/512000000000000000) (9708565984525321421/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417717/131072) (419147/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (715/131072) (by norm_num) hx2
  have hc2r : (-9989873993/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1996837311/2000000000) := cos_encl2 _ (3269/1024) (isub (-9989873993/10000000000) (-1996837311/2000000000) (imul_py (-2496776143/2500000000) (-1248369497/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-2769421/10000000000) (2769421/10000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-281081539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-453195869/10000000000) := sin_encl2 _ (3269/1024) (iadd (-281081539/5000000000) (-453195869/10000000000) (imul_py (-507683251/10000000000) (-31729731/625000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-54479827/10000000000) (54479827/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9989873993/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1996837311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-281081539/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-453195869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6987817067/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3454302863/5000000000) := imul_px (-6987817067/10000000000) (-3454302863/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-196613729/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-313591053/10000000000) := imul_px (-196613729/5000000000) (-313591053/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3012182933/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1545697137/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-196613729/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-313591053/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30775426042484668987/2048000000000000000) := imul_nn (7685342265371243699/512000000000000000) (30775426042484668987/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2562301/1048576) (2580227/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (8963/1048576) (by norm_num) hx3
  have hc3r : (-7770369899/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915335419/2500000000) := cos_encl2 _ (2511/1024) (isub (-7770369899/10000000000) (-1915335419/2500000000) (imul_py (-771599673/1000000000) (-1543142969/2000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-54373169/10000000000) (54373169/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6294897327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606759761/2500000000) := sin_encl2 _ (2511/1024) (iadd (6294897327/10000000000) (1606759761/2500000000) (imul_nn (795106499/1250000000) (6361084379/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-13190933/2000000000) (13190933/2000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7770369899/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1915335419/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6294897327/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606759761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2204936923/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1068498867/2500000000) := imul_px (-2204936923/5000000000) (-1068498867/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (877925949/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (145900037/400000000) := imul_nn (877925949/2500000000) (145900037/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-1397690913/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-591300597/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1559238169/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (208369367/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1941713196903820507/102400000000000000) := imul_nn (9697822203207670689/512000000000000000) (1941713196903820507/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95945/1048576) (118071/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (209/2048) (11063/1048576) (by norm_num) hx4
  have hc4r : (4968335753/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1991744311/2000000000) := cos_encl2 _ (209/2048) (isub (4968335753/5000000000) (1991744311/2000000000) (imul_nn (1989483939/2000000000) (4973986683/5000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-10748189/10000000000) (10748189/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (228431157/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (224738699/2000000000) := sin_encl2 _ (209/2048) (iadd (228431157/2500000000) (224738699/2000000000) (imul_nn (1018680711/10000000000) (254684353/2500000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-104956083/10000000000) (104956083/10000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4968335753/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1991744311/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (228431157/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (224738699/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4757693111/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4872664871/10000000000) := imul_nn (4757693111/10000000000) (4872664871/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (54686589/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (549807703/10000000000) := imul_nn (54686589/1250000000) (549807703/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1680001099/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3690063677/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (71119381/200000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (155348703/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4508518424104137487/204800000000000000) := imul_nn (22517645832852439497/1024000000000000000) (4508518424104137487/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3292517/1048576) (3318427/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (12955/1048576) (by norm_num) hx5
  have hc5r : (-10000750333/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199946613/200000000) := cos_encl2 _ (807/256) (isub (-10000750333/10000000000) (-199946613/200000000) (imul_py (-2499855519/2500000000) (-9998658907/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-1328257/10000000000) (1328257/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-231050261/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8020341/5000000000) := sin_encl2 _ (807/256) (iadd (-231050261/10000000000) (8020341/5000000000) (imul_py (-107508893/10000000000) (-53750343/5000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-15442671/1250000000) (15442671/1250000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10000750333/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-199946613/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-231050261/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8020341/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2180702089/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-170065437/400000000) := imul_px (-2180702089/5000000000) (-170065437/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-100762797/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1399093/2000000000) := imul_px (-100762797/10000000000) (1399093/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-50070099/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-70196531/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3455206253/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (48633913/125000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10038511602302087257/409600000000000000) := imul_nn (25068506733956649911/1024000000000000000) (10038511602302087257/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1483377/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11561/2048) (3569/262144) (by norm_num) hx6
  have hc6r : (1987511983/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8113003641/10000000000) := cos_encl2 _ (11561/2048) (isub (1987511983/2500000000) (8113003641/10000000000) (imul_nn (803115359/1000000000) (8031897983/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-40552829/5000000000) (40552829/5000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-303329183/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22841127/39062500) := sin_encl2 _ (11561/2048) (iadd (-303329183/500000000) (-22841127/39062500) (imul_py (-5957232143/10000000000) (-5956680029/10000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-109351517/10000000000) (109351517/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1987511983/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8113003641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-303329183/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-22841127/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1534428819/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3220680259/10000000000) := imul_nn (1534428819/5000000000) (3220680259/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2408297481/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2257171141/10000000000) := imul_px (-2408297481/10000000000) (-2257171141/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1033727829/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2659108011/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (261727193/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1633541899/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13627695251377860663/512000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (13627695251377860663/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (778087/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3009/2048) (7783/524288) (by norm_num) hx7
  have hc7r : (845742/9765625) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (232303923/2000000000) := cos_encl2 _ (3009/2048) (isub (845742/9765625) (232303923/2000000000) (imul_nn (63357741/625000000) (1013835567/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-9230253/625000000) (9230253/625000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4966163833/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9963524409/10000000000) := sin_encl2 _ (3009/2048) (iadd (4966163833/5000000000) (9963524409/10000000000) (imul_nn (2486844487/2500000000) (9948474127/10000000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-7525141/5000000000) (7525141/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (845742/9765625) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (232303923/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4966163833/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9963524409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (308020279/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (26616631/625000000) := imul_nn (308020279/10000000000) (26616631/625000000) hp7 hc7 (by norm_num)
  have hi7 : (1766291983/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1826541363/5000000000) := imul_nn (1766291983/5000000000) (1826541363/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2375475937/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3084974107/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2289746369/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (42292997/80000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58251395907102205451/2048000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (58251395907102205451/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3437797/1048576) (3471131/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6747/2048) (16667/1048576) (by norm_num) hx8
  have hc8r : (-495381243/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9857977499/10000000000) := cos_encl2 _ (6747/2048) (isub (-495381243/500000000) (-9857977499/10000000000) (imul_py (-2470856359/2500000000) (-9882176923/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-94529/39062500) (94529/39062500) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1679561611/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170647171/1250000000) := sin_encl2 _ (6747/2048) (iadd (-1679561611/10000000000) (-170647171/1250000000) (imul_py (-380616413/2500000000) (-1522273327/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-157095959/10000000000) (157095959/10000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-495381243/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9857977499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1679561611/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-170647171/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1695446091/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3266036869/10000000000) := imul_px (-1695446091/5000000000) (-3266036869/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-287415623/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-56536947/1250000000) := imul_px (-287415623/5000000000) (-56536947/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-203083249/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-90531381/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1001165373/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4834329049/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61550852084944490443/2048000000000000000) := imul_nn (7685342265374489611/256000000000000000) (61550852084944490443/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5160511/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10045/2048) (17471/1048576) (by norm_num) hx9
  have hc9r : (1748306461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037828117/5000000000) := cos_encl2 _ (10045/2048) (isub (1748306461/10000000000) (1037828117/5000000000) (imul_nn (1911848641/10000000000) (956057027/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-8177109/500000000) (8177109/500000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9847347737/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782267367/10000000000) := sin_encl2 _ (10045/2048) (iadd (-9847347737/10000000000) (-9782267367/10000000000) (imul_py (-9815488773/10000000000) (-9814126331/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-7964741/2500000000) (7964741/2500000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748306461/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1037828117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9847347737/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9782267367/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (544096561/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (41783457/625000000) := imul_nn (544096561/10000000000) (41783457/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-3171671483/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3805467/12500000) := imul_px (-3171671483/10000000000) (-3805467/12500000) hp9 hs9 (by norm_num)
  have hS9 : (-117829921/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9749451/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (832990009/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1789955449/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32251158105033599097/1024000000000000000) := imul_nn (3221546803606660201/102400000000000000) (32251158105033599097/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (83399/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (127/2048) (18375/1048576) (by norm_num) hx10
  have hc10r : (623024163/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (31223871/31250000) := cos_encl2 _ (127/2048) (isub (623024163/625000000) (31223871/31250000) (imul_nn (9979246433/10000000000) (1996155779/2000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-434393/400000000) (434393/400000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222361921/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (49663791/625000000) := sin_encl2 _ (127/2048) (iadd (222361921/5000000000) (49663791/625000000) (imul_nn (19363271/312500000) (309859913/5000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-17490083/1000000000) (17490083/1000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (623024163/625000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (31223871/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222361921/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (49663791/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1466711233/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (380997341/1250000000) := imul_nn (1466711233/5000000000) (380997341/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (26174003/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (48480273/2000000000) := imul_nn (26174003/2000000000) (48480273/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1231051391/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1767725639/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (120482503/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1016178407/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67172240276925754419/2048000000000000000) := imul_nn (16774476380854449547/512000000000000000) (67172240276925754419/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (44121/32768) (45319/32768) hx11r (by norm_num)
  have hd11 := dtrig _ (2795/2048) (599/32768) (by norm_num) hx11
  have hc11r : (1866677603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (139055397/625000000) := cos_encl2 _ (2795/2048) (isub (1866677603/10000000000) (139055397/625000000) (imul_nn (1022805529/5000000000) (2045952897/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-35786691/2000000000) (35786691/2000000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4874715491/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2456466649/2500000000) := sin_encl2 _ (2795/2048) (iadd (4874715491/5000000000) (2456466649/2500000000) (imul_nn (9786831061/10000000000) (9788466517/10000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-37400079/10000000000) (37400079/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1866677603/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (139055397/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4874715491/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2456466649/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (1305477/25000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (4038499/62500000) := imul_nn (1305477/25000000) (4038499/62500000) hp11 hc11 (by norm_num)
  have hi11 : (681834823/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2853665033/10000000000) := imul_nn (681834823/2500000000) (2853665033/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1492146791/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2090805559/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (922799829/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4886021847/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69609689980536259609/2048000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (69609689980536259609/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329181/524288) (1349091/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5231/2048) (9955/524288) (by norm_num) hx12
  have hc12r : (-8429108763/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8217151647/10000000000) := cos_encl2 _ (5231/2048) (isub (-8429108763/10000000000) (-8217151647/10000000000) (imul_py (-416194023/500000000) (-166447599/200000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-105228303/10000000000) (105228303/10000000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5382882347/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (142499583/250000000) := sin_encl2 _ (5231/2048) (iadd (5382882347/10000000000) (142499583/250000000) (imul_nn (5540933323/10000000000) (692741543/1250000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-4939093/312500000) (4939093/312500000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8429108763/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8217151647/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5382882347/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (142499583/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-73144057/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2194855867/10000000000) := imul_px (-73144057/312500000) (-2194855867/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1437803683/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (791390723/5000000000) := imul_nn (1437803683/10000000000) (791390723/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (321841879/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1986755251/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5129002999/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6468803293/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-38493383/400000000) (-301726761/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (70078008749/10000000000) (44240865881/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-219432171/78125000) (-6584567601/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (20514178143/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (61841734597/10000000000) := iadd (20514178143/5000000000) (61841734597/10000000000) (iadd (34557837087/5000000000) (88180005001/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4397353251/5000000000) (27175280687/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-783331649/2500000000) (-480844031/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (4313411049/2500000000) (2374172169/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-1558890139/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (13054963087/10000000000) := isub (-1558890139/2000000000) (13054963087/10000000000) (isub (11198926657/10000000000) (30308607283/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1028838687/10000000000) (283433221/2500000000) hM hr12 (by norm_num)
  have u2 := imul_nn (9822417641/5000000000) (4329927407/2000000000) hT hi12 (by norm_num)
  have hY := iadd (20673673969/10000000000) (22783369919/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1280615293/400000000) (-29988504331/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-766659763/10000000000) (-168492619/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-31341411849/10000000000) (-3652730571/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-117094437033/625000000) (-934608082771/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (853942871/2000000000) (8548889161/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (410266006763/10000000000) (438515823449/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (306950551/5000000000) (270620463/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (82175981573/2000000000) (109967231441/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-500240349/2500000000) (-23428519/250000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-148267921893/5000000000) (-268756588713/10000000000) hw hi12 (by norm_num)
  have hZI := isub (266755627317/10000000000) (147799351513/5000000000) g3 g4 (by norm_num)
  have hPR2 : (32490004019/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (54559542931/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8668941223/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (3847304723/1250000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (32490004019/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8668941223/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (33/64) (17/32) (28013/2048) (4658727/16777216) (32490004019/10000000000) (8668941223/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28013/2048) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28013/2048) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (9708565984499829591/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (9708565984499829591/1024000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3353173/1048576) (3364267/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (205/64) (5547/1048576) (by norm_num) hx2
  have hc2r : (-2496081963/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977682139/10000000000) := cos_encl2 _ (205/64) (isub (-2496081963/2500000000) (-9977682139/10000000000) (imul_py (-399242993/400000000) (-4990467583/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3253027/10000000000) (3253027/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-133547089/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-562126439/10000000000) := sin_encl2 _ (205/64) (iadd (-133547089/2000000000) (-562126439/10000000000) (imul_py (-122987049/2000000000) (-614926639/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-264001/50000000) (264001/50000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2496081963/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977682139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-133547089/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-562126439/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6983937597/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1726026241/2500000000) := imul_px (-6983937597/10000000000) (-1726026241/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-233537137/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-194483041/5000000000) := imul_px (-233537137/5000000000) (-194483041/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3016062403/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (773973759/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-233537137/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-194483041/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (15387713021216828657/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (15387713021216828657/1024000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1290111/524288) (1299073/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5057/2048) (4481/524288) (by norm_num) hx3
  have hc3r : (-246150213/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7770056687/10000000000) := cos_encl2 _ (5057/2048) (isub (-246150213/312500000) (-7770056687/10000000000) (imul_py (-7823574627/10000000000) (-1955822219/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-53232189/10000000000) (53232189/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6161202481/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (157379087/250000000) := sin_encl2 _ (5057/2048) (iadd (6161202481/10000000000) (157379087/250000000) (imul_nn (3114034619/5000000000) (6228296723/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-66866757/10000000000) (66866757/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-246150213/312500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7770056687/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6161202481/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (157379087/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-894055877/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4334643783/10000000000) := imul_px (-894055877/2000000000) (-4334643783/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1718560051/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (111645573/312500000) := imul_nn (1718560051/5000000000) (111645573/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-727108491/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1238748747/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (742511457/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1591846127/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (19417131969012685227/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (19417131969012685227/1024000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (117949/1048576) (140099/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (63/512) (11075/1048576) (by norm_num) hx4
  have hc4r : (9910875871/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9937356171/10000000000) := cos_encl2 _ (63/512) (isub (9910875871/10000000000) (9937356171/10000000000) (imul_nn (4961919621/5000000000) (12405491/12500000) pt6.1 hd4.1 (by norm_num)) (imul_px (-12963371/10000000000) (12963371/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (44899071/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (66609349/500000000) := sin_encl2 _ (63/512) (iadd (44899071/400000000) (66609349/500000000) (imul_nn (1227297647/10000000000) (306841527/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-13102609/1250000000) (13102609/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9910875871/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9937356171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (44899071/400000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (66609349/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4745342123/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1215552771/2500000000) := imul_nn (4745342123/10000000000) (1215552771/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (537443551/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (130364137/2000000000) := imul_nn (537443551/10000000000) (130364137/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3291125141/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3623462337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3507489379/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3835512939/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (45085184240990307171/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (45085184240990307171/2048000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (829543/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3253/1024) (3225/262144) (by norm_num) hx5
  have hc5r : (-9998142963/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-199774723/200000000) := cos_encl2 _ (3253/1024) (isub (-9998142963/10000000000) (-199774723/200000000) (imul_py (-312306803/312500000) (-9993061417/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4325267/10000000000) (4325267/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474527049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-114302291/5000000000) := sin_encl2 _ (3253/1024) (iadd (-474527049/10000000000) (-114302291/5000000000) (imul_py (-351579119/10000000000) (-343313/9765625) pt9.2 hd5.1 (by norm_num)) (imul_nx (-12294793/1000000000) (12294793/1000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9998142963/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-199774723/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474527049/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-114302291/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4360267083/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4247980881/10000000000) := imul_px (-4360267083/10000000000) (-4247980881/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-103472449/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-12152537/1250000000) := imul_px (-103472449/5000000000) (-12152537/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-534570971/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-39032409/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3300544481/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3738292643/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (50192558011459340573/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (50192558011459340573/2048000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5932943/1048576) (5961841/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (363/64) (14449/1048576) (by norm_num) hx6
  have hc6r : (1621820473/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8268053821/10000000000) := cos_encl2 _ (363/64) (isub (1621820473/2000000000) (8268053821/10000000000) (imul_nn (1637637873/2000000000) (8188966821/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-79087/10000000) (79087/10000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1463062651/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5626023673/10000000000) := sin_encl2 _ (363/64) (iadd (-1463062651/2500000000) (-5626023673/10000000000) (imul_py (-5739409587/10000000000) (-573886469/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112841017/10000000000) (112841017/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1621820473/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8268053821/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1463062651/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5626023673/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3130255433/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3282231699/10000000000) := imul_nn (3130255433/10000000000) (3282231699/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2323212071/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5429359/25000000) := imul_px (-2323212071/10000000000) (-5429359/25000000) hp6 hs6 (by norm_num)
  have hS6 : (2061113491/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (531542631/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (97733241/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1566549043/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (54510781005460318927/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (54510781005460318927/2048000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (777917/524288) (793411/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3069/2048) (7747/524288) (by norm_num) hx7
  have hc7r : (287263747/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (869359679/10000000000) := cos_encl2 _ (3069/2048) (isub (287263747/5000000000) (869359679/10000000000) (imul_nn (721904177/10000000000) (180495749/2500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147376683/10000000000) (147376683/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9962145951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4992285581/5000000000) := sin_encl2 _ (3069/2048) (iadd (9962145951/10000000000) (4992285581/5000000000) (imul_nn (4986407069/5000000000) (398956119/400000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-10668187/10000000000) (10668187/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (287263747/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (869359679/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9962145951/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4992285581/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (102169737/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (318746931/10000000000) := imul_nn (102169737/5000000000) (318746931/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1771594647/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1830399713/5000000000) := imul_nn (1771594647/5000000000) (1830399713/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (453090593/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1488230043/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (565065213/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5227348469/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (58251395907051053713/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (58251395907051053713/2048000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1735561/524288) (1752183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1703/512) (8311/524288) (by norm_num) hx8
  have hc8r : (-2464807309/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9799806967/10000000000) := cos_encl2 _ (1703/512) (isub (-2464807309/2500000000) (-9799806967/10000000000) (imul_py (-2457533911/2500000000) (-9828900559/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-3636699/1250000000) (3636699/1250000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-248894531/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1679271531/10000000000) := sin_encl2 _ (1703/512) (iadd (-248894531/1250000000) (-1679271531/10000000000) (imul_py (-458832297/2500000000) (-1835098591/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7791353/500000000) (7791353/500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2464807309/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9799806967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-248894531/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1679271531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3374328743/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3246764447/10000000000) := imul_px (-3374328743/10000000000) (-3246764447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-170368687/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-278178903/5000000000) := imul_px (-170368687/2500000000) (-278178903/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-554437889/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-270304361/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (959761739/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4670990663/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (15387713021223327673/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (15387713021223327673/512000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5160385/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10113/2048) (17471/1048576) (by norm_num) hx9
  have hc9r : (2074200257/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2399299587/10000000000) := cos_encl2 _ (10113/2048) (isub (2074200257/10000000000) (2399299587/10000000000) (imul_nn (1118297337/5000000000) (223690517/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-162394417/10000000000) (162394417/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-244596819/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2426994711/2500000000) := sin_encl2 _ (10113/2048) (iadd (-244596819/250000000) (-2426994711/2500000000) (imul_py (-4873301121/5000000000) (-4872624681/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-18635259/5000000000) (18635259/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2074200257/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2399299587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-244596819/250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2426994711/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (645519107/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (772775603/10000000000) := imul_nn (645519107/10000000000) (772775603/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3151227219/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3021254009/10000000000) := imul_px (-3151227219/10000000000) (-3021254009/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-463356671/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (251235621/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (687819737/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (824868327/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (6450231621001599043/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (6450231621001599043/204800000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (82999/1048576) (119753/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (99/1024) (18377/1048576) (by norm_num) hx10
  have hc10r : (9934855623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1994043793/2000000000) := cos_encl2 _ (99/1024) (isub (9934855623/10000000000) (1994043793/2000000000) (imul_nn (4975886503/5000000000) (4976650791/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-16917383/10000000000) (16917383/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (790704923/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (227945957/2000000000) := sin_encl2 _ (99/1024) (iadd (790704923/10000000000) (227945957/2000000000) (imul_nn (965143231/10000000000) (965291477/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-43609577/2500000000) (43609577/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934855623/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1994043793/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (790704923/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (227945957/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1461777609/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3041444569/10000000000) := imul_nn (1461777609/5000000000) (3041444569/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (232682747/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (173838959/5000000000) := imul_nn (232682747/10000000000) (173838959/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2460198547/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3543915811/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (230125621/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (499353643/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (33586120138437259321/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (33586120138437259321/1024000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (362549/262144) (372171/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1435/1024) (4811/262144) (by norm_num) hx11
  have hc11r : (1505015707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (466773531/2500000000) := cos_encl2 _ (1435/1024) (isub (1505015707/10000000000) (466773531/2500000000) (imul_nn (1685912931/10000000000) (16861969/100000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-22612153/1250000000) (22612153/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1964841191/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9887757803/10000000000) := sin_encl2 _ (1435/1024) (iadd (1964841191/2000000000) (9887757803/10000000000) (imul_nn (9855151899/10000000000) (9856811859/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-3868243/1250000000) (3868243/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1505015707/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (466773531/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1964841191/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9887757803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (21050913/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (542248479/10000000000) := imul_nn (21050913/500000000) (542248479/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (27482571/100000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2871639709/10000000000) := imul_nn (27482571/100000000) (2871639709/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2881216807/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (408616429/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (114648737/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4869054281/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (69609689980484995819/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (69609689980484995819/2048000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1348885/524288) (1368811/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1327/512) (9963/524288) (by norm_num) hx12
  have hc12r : (-8625605203/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-842548029/1000000000) := cos_encl2 _ (1327/512) (isub (-8625605203/10000000000) (-842548029/1000000000) (imul_py (-8526312483/10000000000) (-852477301/1000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-1241159/125000000) (1241159/125000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5062162929/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (538715593/1000000000) := sin_encl2 _ (1327/512) (iadd (5062162929/10000000000) (538715593/1000000000) (imul_nn (1306046929/2500000000) (5225131143/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162024787/10000000000) (162024787/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8625605203/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-842548029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5062162929/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (538715593/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2395173303/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2250501833/10000000000) := imul_px (-2395173303/10000000000) (-2250501833/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1352137393/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1495914983/10000000000) := imul_nn (1352137393/10000000000) (1495914983/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (30377719/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1835662457/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5020896977/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (397810579/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp69 rp70 h1 h2
  have hx13r : (71851926350543759787/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1798285994516909673/51200000000000000) := imul_nn (71851926350543759787/2048000000000000000) (1798285994516909673/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (961549/262144) (971763/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (59/16) (5107/262144) (by norm_num) hx13
  have hc13r : (-4323856551/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4221898059/5000000000) := cos_encl2 _ (59/16) (isub (-4323856551/5000000000) (-4221898059/5000000000) (imul_py (-8546565541/10000000000) (-8544943679/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-101147561/10000000000) (101147561/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1339609753/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5024451199/10000000000) := sin_encl2 _ (59/16) (iadd (-1339609753/2500000000) (-5024451199/10000000000) (imul_py (-5191937737/10000000000) (-2595476237/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-6660051/400000000) (6660051/400000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4323856551/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4221898059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1339609753/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5024451199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2304222741/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2161499423/10000000000) := imul_px (-2304222741/10000000000) (-2161499423/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1427780603/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-643096317/5000000000) := imul_px (-1427780603/10000000000) (-643096317/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1818179237/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-162918483/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1796558187/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (507877663/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (152736077/10000000000) (110085071/1250000000) hM hS13 (by norm_num)
  have e2 := imul_nn (49147445793/10000000000) (3477275679/500000000) hT hI13 (by norm_num)
  have e3 := icmul (-29954895633/10000000000) (-28099492499/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (19345286237/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (42326701649/10000000000) := iadd (19345286237/10000000000) (42326701649/10000000000) (iadd (4930018187/1000000000) (17606548537/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-24896981701/10000000000) (-445687057/1000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2460032431/10000000000) (-16842733/100000000) hM hI13 (by norm_num)
  have f3 := icmul (-18561147839/10000000000) (-8360252121/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-6492204159/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (165643097/100000000) := isub (-6492204159/10000000000) (165643097/100000000) (isub (-23212708401/10000000000) (-1996838139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (506601427/5000000000) (1116107891/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-9775556453/5000000000) (-8796414613/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-4634477513/2500000000) (-3295344267/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31552550073/10000000000) (-29565470379/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (602902797/10000000000) (69158123/1000000000) hM hi13 (by norm_num)
  have hYI := isub (-32244131303/10000000000) (-3771046647/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-938827075959/5000000000) (-936677371263/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (213722229/500000000) (855834961/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (25307844969/625000000) (432653339659/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1221944557/10000000000) (-549775913/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (403703574947/10000000000) (216051781873/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-98601719/500000000) (-923920949/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (24094950707/1000000000) (134043908863/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-135029926053/5000000000) (-241873428019/10000000000) g3 g4 (by norm_num)
  have hPR2 : (30171490333/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (10873110263/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (686082953/1000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (1556795233/500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30171490333/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (686082953/1000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (33/64) (17/32) (7011/512) (2235183/8388608) (30171490333/10000000000) (686082953/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp71 rp72 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt9.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6917848761/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3418923653/5000000000) := imul_px (-6917848761/10000000000) (-3418923653/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-19780859/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-84107363/5000000000) := imul_px (-19780859/625000000) (-84107363/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3082151239/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1581076347/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-19780859/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-84107363/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt73.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt73.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt73.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt73.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4276268807/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4082042803/10000000000) := imul_px (-4276268807/10000000000) (-4082042803/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (88057721/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3725606307/10000000000) := imul_nn (88057721/250000000) (3725606307/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-18658087/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-919890109/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (400726887/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3557391581/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4665813401/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4783316847/10000000000) := imul_nn (4665813401/10000000000) (4783316847/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (230034119/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (54701679/1250000000) := imul_nn (230034119/10000000000) (54701679/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3471695833/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1931713369/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (687169843/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3995005013/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp80 rp81 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4254059829/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-258873629/625000000) := imul_px (-4254059829/10000000000) (-258873629/625000000) hp5 hc5 (by norm_num)
  have hi5 : (1607833/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (53133001/2500000000) := imul_nn (1607833/5000000000) (53133001/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-195590999/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-139275663/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3439064881/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4207537017/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1428145277/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3070966879/10000000000) := imul_nn (1428145277/5000000000) (3070966879/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2505446071/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2275692369/10000000000) := imul_px (-2505446071/10000000000) (-2275692369/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1036963279/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2792415553/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (93361881/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (241480581/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt85.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt85.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt85.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt85.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (25041003/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (621546993/10000000000) := imul_nn (25041003/625000000) (621546993/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (424636091/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1767067021/5000000000) := imul_nn (424636091/1250000000) (1767067021/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1237291303/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1706981273/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2165353769/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (546597869/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp89 rp90 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt88.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-16528031/50000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3176842983/10000000000) := imul_px (-16528031/50000000) (-3176842983/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-45474481/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-23805429/1000000000) := imul_px (-45474481/1000000000) (-23805429/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-415511797/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (237119563/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (484495341/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (13069811/25000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt91.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt91.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (32775781/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (545071971/10000000000) := imul_nn (32775781/1000000000) (545071971/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-773828239/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2960665331/10000000000) := imul_px (-773828239/2500000000) (-2960665331/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-62908223/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (391095767/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (195162443/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2267259069/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1417943761/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1471797641/5000000000) := imul_nn (1417943761/5000000000) (1471797641/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-9278327/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (131788091/10000000000) := imul_px (-9278327/1250000000) (131788091/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1166310869/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (58215419/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (176605789/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (59976179/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt97.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (598075611/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (51143447/625000000) := imul_nn (598075611/10000000000) (51143447/625000000) hp11 hc11 (by norm_num)
  have hi11 : (644211077/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (170590819/625000000) := imul_nn (644211077/2500000000) (170590819/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2930697349/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (284005123/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (410408433/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (641062533/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1098612531/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1995806563/10000000000) := imul_px (-1098612531/5000000000) (-1995806563/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (365772737/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (841658861/5000000000) := imul_nn (365772737/2500000000) (841658861/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (733472287/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (509655081/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1186589603/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3405908993/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13r : (895167325753749051/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3588620646025685813/102400000000000000) := imul_nn (895167325753749051/25600000000000000) (3588620646025685813/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (465497/131072) (475687/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7353/2048) (5095/131072) (by norm_num) hx13
  have hc13r : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8627444/9765625) := cos_encl2 _ (7353/2048) (isub (-286830767/312500000) (-8627444/9765625) (imul_py (-450497357/500000000) (-450157003/500000000) pt103.1 hd13.1 (by norm_num)) (imul_nx (-42159351/2500000000) (42159351/2500000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3984790483/10000000000) := sin_encl2 _ (7353/2048) (iadd (-4688533201/10000000000) (-3984790483/10000000000) (imul_py (-4338300651/10000000000) (-4335023033/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-7004651/200000000) (7004651/200000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8627444/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3984790483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2349598217/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1086335743/5000000000) := imul_px (-2349598217/10000000000) (-1086335743/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-240040699/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-979980537/10000000000) := imul_px (-240040699/2000000000) (-979980537/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-161612593/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (375603919/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3546154917/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5831837449/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (11512887600442471/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4615381387332447829/128000000000000000) := imul_nn (11512887600442471/320000000000000) (4615381387332447829/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4782951/1048576) (4867225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (589/128) (42137/1048576) (by norm_num) hx14
  have hc14r : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88215009/1250000000) := cos_encl2 _ (589/128) (isub (-188172737/1250000000) (-88215009/1250000000) (imul_py (-221199497/2000000000) (-1105104483/10000000000) pt106.1 hd14.1 (by norm_num)) (imul_nx (-399384411/10000000000) (399384411/10000000000) pt106.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494309059/500000000) := sin_encl2 _ (589/128) (iadd (-998309477/1000000000) (-494309059/500000000) (imul_py (-9938650289/10000000000) (-9930625661/10000000000) pt106.2 hd14.1 (by norm_num)) (imul_nx (-44444481/10000000000) (44444481/10000000000) pt106.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-88215009/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-494309059/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-370481407/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-41666151/2500000000) := imul_px (-370481407/10000000000) (-41666151/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1228442763/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2334745101/10000000000) := imul_px (-1228442763/5000000000) (-2334745101/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1986607337/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (41787863/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (1089269391/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (874273087/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-6121269/625000000) (93122219/1000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (14849805369/10000000000) (47781073283/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-2593369849/5000000000) (-291663057/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (9565125367/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (46378991017/10000000000) := iadd (9565125367/10000000000) (46378991017/10000000000) (iadd (2950373013/2000000000) (48712295473/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2714318677/1000000000) (2854755817/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1639262039/10000000000) (-61696899/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (-8599099341/2500000000) (-16343215707/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1509204959/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1944520761/500000000) := isub (1509204959/2500000000) (1944520761/500000000) (isub (-13324805789/5000000000) (70219029/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (37759949/5000000000) (4341579/250000000) hM hr14 (by norm_num)
  have u2 := imul_px (-33568638081/10000000000) (-31829142197/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-33493118183/10000000000) (-31655479037/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5061919303/10000000000) (-71003353/312500000) hT hr14 (by norm_num)
  have v2 := imul_nx (1057931373/10000000000) (1151665091/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-3106792197/5000000000) (-3330038669/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1869362649919/10000000000) (-1860942993163/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2130126953/2500000000) (12809143067/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (15507666351/5000000000) (34628205237/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3147059821/10000000000) (-1989321387/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (27868272881/10000000000) (67267089087/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-94910987/2000000000) (-71003353/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (108620688413/2500000000) (14352531367/312500000) hw hi14 (by norm_num)
  have hZI := isub (-459755558679/10000000000) (-217312380179/5000000000) g3 g4 (by norm_num)
  have hPR2 : (25558747461/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (63525949449/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4965198939/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (39410155273/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25558747461/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4965198939/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (35/64) (13991/1024) (2064475/8388608) (25558747461/10000000000) (4965198939/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt9.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt9.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt9.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt9.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-68433297/100000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3382094973/5000000000) := imul_px (-68433297/100000000) (-3382094973/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-156542237/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-41600679/2500000000) := imul_px (-156542237/5000000000) (-41600679/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (31566703/100000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1617905027/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-156542237/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-41600679/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt73.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt73.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt73.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt73.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2101744837/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2006284607/5000000000) := imul_px (-2101744837/5000000000) (-2006284607/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1731180771/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (915549767/2500000000) := imul_nn (1731180771/5000000000) (915549767/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-523409687/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-19418979/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (787319267/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (27310909/78125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2282917407/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (936164021/2000000000) := imul_nn (2282917407/5000000000) (936164021/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (22510497/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (428236267/10000000000) := imul_nn (22510497/1000000000) (428236267/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (43987693/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (780812189/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1687191019/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3924032619/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt79.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt79.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt79.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt79.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2074207513/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4039116439/10000000000) := imul_px (-2074207513/5000000000) (-4039116439/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (48997/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (20725401/1000000000) := imul_nn (48997/156250000) (20725401/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-314699793/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-67527747/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1688758923/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4131286629/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp117 rp118 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2777434269/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2986183531/10000000000) := imul_nn (2777434269/10000000000) (2986183531/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2436275639/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1106432601/5000000000) := imul_px (-2436275639/10000000000) (-1106432601/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2148034683/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2851128037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (941242207/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1918421427/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp119 rp120 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt85.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt85.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt85.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt85.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (388657497/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (60293343/1000000000) := imul_nn (388657497/10000000000) (60293343/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3295355229/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (857074197/2500000000) := imul_nn (3295355229/10000000000) (857074197/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (126834609/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3454061467/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1059149359/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1069343643/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp121 rp122 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt88.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-639985739/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-768820623/2500000000) := imul_px (-639985739/2000000000) (-768820623/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-440206993/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-57610983/2500000000) := imul_px (-440206993/10000000000) (-57610983/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-132647303/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15151159/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3796390443/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5116274283/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp123 rp124 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt91.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt91.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (7917407/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (526676409/10000000000) := imul_nn (7917407/250000000) (526676409/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1495424823/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2860745547/10000000000) := imul_px (-1495424823/5000000000) (-2860745547/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-69308047/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (113181923/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (805540797/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (70485273/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (68391793/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (177473351/625000000) := imul_nn (68391793/250000000) (177473351/625000000) hp10 hc10 (by norm_num)
  have hi10 : (-71603573/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (127130923/10000000000) := imul_px (-71603573/10000000000) (127130923/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (477826297/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3745029/10000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (91742153/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2382659659/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt97.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (144020531/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (394101599/5000000000) := imul_nn (144020531/2500000000) (394101599/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (496416813/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (164317519/625000000) := imul_nn (496416813/2000000000) (164317519/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2965213609/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2266616099/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3216021289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5011739963/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp129 rp130 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1056774503/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1919801341/10000000000) := imul_px (-1056774503/5000000000) (-1919801341/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1407372847/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1619212597/10000000000) := imul_nn (1407372847/10000000000) (1619212597/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (851664603/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2613430857/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (577924267/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (82886907/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp131 rp132 h1 h2
  have hx13r : (895167325753749051/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3588620646025685813/102400000000000000) := imul_nn (895167325753749051/25600000000000000) (3588620646025685813/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (465497/131072) (475687/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7353/2048) (5095/131072) (by norm_num) hx13
  have hc13r : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8627444/9765625) := cos_encl2 _ (7353/2048) (isub (-286830767/312500000) (-8627444/9765625) (imul_py (-450497357/500000000) (-450157003/500000000) pt103.1 hd13.1 (by norm_num)) (imul_nx (-42159351/2500000000) (42159351/2500000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3984790483/10000000000) := sin_encl2 _ (7353/2048) (iadd (-4688533201/10000000000) (-3984790483/10000000000) (imul_py (-4338300651/10000000000) (-4335023033/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-7004651/200000000) (7004651/200000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8627444/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3984790483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-70540449/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-521829639/2500000000) := imul_px (-70540449/312500000) (-521829639/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1153053561/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-941482213/10000000000) := imul_px (-1153053561/10000000000) (-941482213/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-281125953/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (526112301/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (138813623/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5689470347/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-238394637/10000000000) (159231497/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (4731050237/1000000000) (7773572229/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-917025837/312500000) (-6783785307/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (17727280949/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1024750141/200000000) := iadd (17727280949/10000000000) (1024750141/200000000) (iadd (47072107733/10000000000) (39186324139/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4801310069/2500000000) (3594158791/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2578041251/10000000000) (-1518274001/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-14989696293/10000000000) (-12239268769/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2723848753/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (12378027563/5000000000) := isub (-2723848753/5000000000) (12378027563/5000000000) (isub (-707478651/400000000) (9766358833/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (228300467/2500000000) (1022836511/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-3150853979/2000000000) (-12835050481/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-14841068027/10000000000) (-1181221397/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30841606937/10000000000) (-28456022501/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (102974617/2500000000) (104495479/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-7841021083/2500000000) (-28867920969/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1869348001481/10000000000) (-930464172363/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6390380859/5000000000) (8539428711/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (388435026533/10000000000) (210983435779/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1969283737/10000000000) (-601642991/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (96616435699/2500000000) (52595448197/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-963800217/2500000000) (-2667752109/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (87601546811/5000000000) (107772918493/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-109700518927/5000000000) (-177870845731/10000000000) g3 g4 (by norm_num)
  have hPR2 : (26110732439/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (3834702721/625000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1894961517/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (39297899563/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (26110732439/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1894961517/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (35/64) (9/16) (13991/1024) (2063015/8388608) (26110732439/10000000000) (1894961517/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp71 rp72 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt133.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6912749217/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-341488631/500000000) := imul_px (-6912749217/10000000000) (-341488631/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-4614739/100000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-19495027/625000000) := imul_px (-4614739/100000000) (-19495027/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3087250783/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (158511369/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-4614739/100000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-19495027/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4394757061/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1050718873/2500000000) := imul_px (-4394757061/10000000000) (-1050718873/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (211156007/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (716765437/2000000000) := imul_nn (211156007/625000000) (716765437/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-653753139/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-64540507/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (729255553/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3271906753/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (580467697/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4769215413/10000000000) := imul_nn (580467697/1250000000) (4769215413/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (426402971/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (127462797/2000000000) := imul_nn (426402971/10000000000) (127462797/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1668117649/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3736567301/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3343425183/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1954610369/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp80 rp81 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt136.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt136.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt136.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt136.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1063511547/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4142486721/10000000000) := imul_px (-1063511547/2500000000) (-4142486721/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-201832757/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (6607771/10000000000) := imul_px (-201832757/10000000000) (6607771/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-91781089/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-20295971/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1570796213/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3915828509/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt137.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt137.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt137.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt137.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (29841259/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1596595107/5000000000) := imul_nn (29841259/100000000) (1596595107/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-585611407/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2110773609/10000000000) := imul_px (-585611407/2500000000) (-2110773609/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (206631501/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1393635397/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (399573399/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18050549/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt138.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt138.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt138.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt138.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (197970717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (413220281/10000000000) := imul_nn (197970717/10000000000) (413220281/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (856697963/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (355233703/1000000000) := imul_nn (856697963/2500000000) (355233703/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2264285727/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (128019643/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (84518773/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (535739193/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp89 rp90 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt139.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt139.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt139.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt139.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1641790181/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1571410487/5000000000) := imul_px (-1641790181/5000000000) (-1571410487/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-660641167/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-17551637/400000000) := imul_px (-660641167/10000000000) (-17551637/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-203858927/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (57670101/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3565297483/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (983720201/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt140.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt140.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt140.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt140.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (262859051/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (746972013/10000000000) := imul_nn (262859051/5000000000) (746972013/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-766473501/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2919286559/10000000000) := imul_px (-766473501/2500000000) (-2919286559/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-493576533/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (402321057/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (499403479/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (999657223/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (3221546803606660201/102400000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (120263/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (163/2048) (36807/1048576) (by norm_num) hx10
  have hc10r : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998126027/5000000000) := cos_encl2 _ (163/2048) (isub (9934294733/10000000000) (4998126027/5000000000) (imul_nn (9962202787/10000000000) (1246043/1250000) pt141.1 hd10.1 (by norm_num)) (imul_px (-13954027/5000000000) (13954027/5000000000) pt141.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (22899323/200000000) := sin_encl2 _ (163/2048) (iadd (222330447/5000000000) (22899323/200000000) (imul_nn (158913723/2000000000) (795058429/10000000000) pt141.2 hd10.1 (by norm_num)) (imul_px (-349907721/10000000000) (349907721/10000000000) pt141.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4998126027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (22899323/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (352510301/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1470812741/5000000000) := imul_nn (352510301/1250000000) (1470812741/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (126227417/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (336932441/10000000000) := imul_nn (126227417/10000000000) (336932441/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (18612047/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (936566899/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (39101931/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2336246887/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (16774476380854449547/512000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1411701/1048576) (1488267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (177/128) (38283/1048576) (by norm_num) hx11
  have hc11r : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2227449481/10000000000) := cos_encl2 _ (177/128) (isub (1508877461/10000000000) (2227449481/10000000000) (imul_nn (1867540723/10000000000) (1868786219/10000000000) pt142.1 hd11.1 (by norm_num)) (imul_px (-179331631/5000000000) (179331631/5000000000) pt142.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (989205859/1000000000) := sin_encl2 _ (177/128) (iadd (2437263581/2500000000) (989205859/1000000000) (imul_nn (9817282801/10000000000) (9823830113/10000000000) pt142.2 hd11.1 (by norm_num)) (imul_px (-68228477/10000000000) (68228477/10000000000) pt142.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2227449481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (989205859/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (101644077/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (623115029/10000000000) := imul_nn (101644077/2500000000) (623115029/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1313471313/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1383620689/5000000000) := imul_nn (1313471313/5000000000) (1383620689/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2733082183/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (34955061/80000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1626286761/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1020697653/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329365/524288) (1368875/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2635/1024) (19755/524288) (by norm_num) hx12
  have hc12r : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4109554441/5000000000) := cos_encl2 _ (2635/1024) (isub (-1726141549/2000000000) (-4109554441/5000000000) (imul_py (-2106974927/2500000000) (-8421916919/10000000000) pt143.1 hd12.1 (by norm_num)) (imul_px (-202808037/10000000000) (202808037/10000000000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5699986209/10000000000) := sin_encl2 _ (2635/1024) (iadd (5061044339/10000000000) (5699986209/10000000000) (imul_nn (2689302419/5000000000) (538242571/1000000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-317560499/10000000000) (317560499/10000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4109554441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5699986209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-92212881/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-263971603/1250000000) := imul_px (-92212881/400000000) (-263971603/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (162544627/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1522505933/10000000000) := imul_nn (162544627/1250000000) (1522505933/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (213880079/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2257609801/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2276465269/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3312997099/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13r : (35886206460231240609/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1798285994516909673/51200000000000000) := imul_nn (35886206460231240609/1024000000000000000) (1798285994516909673/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1902685/524288) (1943459/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (939/256) (20387/524288) (by norm_num) hx13
  have hc13r : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8444437087/10000000000) := cos_encl2 _ (939/256) (isub (-8841694161/10000000000) (-8444437087/10000000000) (imul_py (-2161583513/2500000000) (-2159949299/2500000000) pt144.1 hd13.1 (by norm_num)) (imul_nx (-195360109/10000000000) (195360109/10000000000) pt144.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234201049/500000000) := sin_encl2 _ (939/256) (iadd (-2680123349/5000000000) (-234201049/500000000) (imul_py (-502403299/1000000000) (-78441167/156250000) pt144.2 hd13.1 (by norm_num)) (imul_nx (-84053427/2500000000) (84053427/2500000000) pt144.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8444437087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-234201049/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1131679331/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2076742561/10000000000) := imul_px (-1131679331/5000000000) (-2076742561/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1372153411/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1151942471/10000000000) := imul_px (-1372153411/10000000000) (-1151942471/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-229449813/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (4521681/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3180777127/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5474051727/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (461538138732924389/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2312803867242355209/64000000000000000) := imul_nn (461538138732924389/12800000000000000) (2312803867242355209/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4867113/1048576) (4950999/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2397/512) (41943/1048576) (by norm_num) hx14
  have hc14r : (-353622823/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (92621387/10000000000) := cos_encl2 _ (2397/512) (isub (-353622823/5000000000) (92621387/10000000000) (imul_py (-9607347/312500000) (-61437831/2000000000) pt145.1 hd14.1 (by norm_num)) (imul_nx (-199905271/5000000000) (199905271/5000000000) pt145.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-10007570459/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2493744867/2500000000) := sin_encl2 _ (2397/512) (iadd (-10007570459/10000000000) (-2493744867/2500000000) (imul_py (-4997636533/5000000000) (-9987276861/10000000000) pt145.2 hd14.1 (by norm_num)) (imul_nx (-12297393/10000000000) (12297393/10000000000) pt145.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-353622823/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (92621387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-10007570459/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2493744867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-87028203/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (455891/200000000) := imul_px (-87028203/5000000000) (455891/200000000) hp14 hc14 (by norm_num)
  have hi14 : (-1231454553/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-94228637/400000000) := imul_px (-1231454553/5000000000) (-94228637/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-200965491/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (20366179/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (717868021/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1559167901/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp147 rp148 h1 h2
  have hx15r : (37888330363607882561/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74164609218491649/2000000000000000) := imul_nn (37888330363607882561/1024000000000000000) (74164609218491649/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1463915/262144) (1485461/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (11521/2048) (10773/262144) (by norm_num) hx15
  have hc15r : (3828060953/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (816523781/1000000000) := cos_encl2 _ (11521/2048) (isub (3828060953/5000000000) (816523781/1000000000) (imul_nn (197683461/250000000) (1978505319/2500000000) pt146.1 hd15.1 (by norm_num)) (imul_nx (-125608267/5000000000) (125608267/5000000000) pt146.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-402386967/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1156512897/2000000000) := sin_encl2 _ (11521/2048) (iadd (-402386967/625000000) (-1156512897/2000000000) (imul_py (-6112958961/10000000000) (-1526949249/2500000000) pt146.2 hd15.1 (by norm_num)) (imul_px (-325232511/10000000000) (325232511/10000000000) pt146.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (3828060953/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (816523781/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-402386967/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1156512897/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1741139973/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (968591481/5000000000) := imul_nn (1741139973/10000000000) (968591481/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1527445387/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1315059281/10000000000) := imul_px (-1527445387/10000000000) (-1315059281/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (-268514937/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (133802797/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-404788683/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1803276521/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp150 rp151 h1 h2
  have hx16r : (19395644406421819211/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4859654882907344859/128000000000000000) := imul_nn (19395644406421819211/512000000000000000) (4859654882907344859/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (191891/1048576) (280173/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (461/2048) (44141/1048576) (by norm_num) hx16
  have hc16r : (4822563507/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4920841191/5000000000) := cos_encl2 _ (461/2048) (isub (4822563507/5000000000) (4920841191/5000000000) (imul_nn (9739086249/10000000000) (9747723147/10000000000) pt149.1 hd16.1 (by norm_num)) (imul_px (-18791847/2000000000) (18791847/2000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (909848199/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1321178529/5000000000) := sin_encl2 _ (461/2048) (iadd (909848199/5000000000) (1321178529/5000000000) (imul_nn (2230037897/10000000000) (2232015559/10000000000) pt149.2 hd16.1 (by norm_num)) (imul_px (-410341499/10000000000) (410341499/10000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4822563507/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4920841191/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (909848199/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1321178529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (132337989/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (282027121/1250000000) := imul_nn (132337989/625000000) (282027121/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (19974021/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (121152677/2000000000) := imul_nn (19974021/500000000) (121152677/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1848892887/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (109926543/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-205048473/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1204519953/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1030561341/5000000000) (-837779589/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-5615604861/10000000000) (16493924591/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (132337989/39062500) (282027121/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (26201797641/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (68249541081/10000000000) := iadd (26201797641/10000000000) (68249541081/10000000000) (iadd (-7676727543/10000000000) (32150069593/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (6315395601/2500000000) (60210546327/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-70577341/625000000) (12014559/625000000) hM hI16 (by norm_num)
  have f3 := icmul (19974021/31250000) (121152677/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (153771353/100000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (54948097063/10000000000) := isub (153771353/100000000) (54948097063/10000000000) (isub (1253467473/500000000) (61339783783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-132200213/1250000000) (-47972521/500000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1364533827/2500000000) (518433483/625000000) hT hi16 (by norm_num)
  have hY := iadd (1100133401/2500000000) (1833871327/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3616290633/1250000000) (30895189771/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-283951587/10000000000) (-36202913/2000000000) hM hi16 (by norm_num)
  have hYI := isub (29111339629/10000000000) (15589570679/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1877644386293/10000000000) (-1869206399917/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (853942871/1000000000) (2567504883/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-423637312423/10000000000) (-79157445117/2000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (21320841/625000000) (31106009/400000000) hwi hi16 (by norm_num)
  have hZ := iadd (-423296178967/10000000000) (-1234404923/31250000) g1 g2 (by norm_num)
  have g3 := imul_nn (452036329/2500000000) (1448212021/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-113740821927/10000000000) (-7467113577/1000000000) hw hi16 (by norm_num)
  have hZI := isub (38239640543/5000000000) (116637245969/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5082346847/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (63991932741/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (185894209/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (20499956453/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5082346847/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (185894209/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (35/64) (7011/512) (961549/4194304) (5082346847/2500000000) (185894209/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c21
end EM

#print axioms EM.RB2_G4x_c21.tile0
#print axioms EM.RB2_G4x_c21.tile1
#print axioms EM.RB2_G4x_c21.tile2
#print axioms EM.RB2_G4x_c21.tile3
#print axioms EM.RB2_G4x_c21.tile4
#print axioms EM.RB2_G4x_c21.tile5
