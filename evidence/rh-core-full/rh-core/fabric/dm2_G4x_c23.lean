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
namespace RB2_G4x_c23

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

theorem pt0 : ((-9946461197/10000000000) ≤ Real.cos (3323/1024) ∧ Real.cos (3323/1024) ≤ (-2486615299/2500000000)) ∧ ((-1033397153/10000000000) ≤ Real.sin (3323/1024) ∧ Real.sin (3323/1024) ≤ (-32293661/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-102745309/125000000) ≤ Real.cos (5193/2048) ∧ Real.cos (5193/2048) ≤ (-8219624719/10000000000)) ∧ ((5695416531/10000000000) ≤ Real.sin (5193/2048) ∧ Real.sin (5193/2048) ≤ (1423854133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4382090277/5000000000) ≤ Real.cos (11839/2048) ∧ Real.cos (11839/2048) ≤ (1752836111/2000000000)) ∧ ((-192620411/400000000) ≤ Real.sin (11839/2048) ∧ Real.sin (11839/2048) ≤ (-2407755137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-113497503/2500000000) ≤ Real.cos (1655/1024) ∧ Real.cos (1655/1024) ≤ (-453990011/10000000000)) ∧ ((9989689337/10000000000) ≤ Real.sin (1655/1024) ∧ Real.sin (1655/1024) ≤ (4994844669/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4760819381/5000000000) ≤ Real.cos (3535/1024) ∧ Real.cos (3535/1024) ≤ (-9521638761/10000000000)) ∧ ((-305587881/1000000000) ≤ Real.sin (3535/1024) ∧ Real.sin (3535/1024) ≤ (-3055878809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3512446107/10000000000) ≤ Real.cos (5193/1024) ∧ Real.cos (5193/1024) ≤ (878111527/2500000000)) ∧ ((-4681418651/5000000000) ≤ Real.sin (5193/1024) ∧ Real.sin (5193/1024) ≤ (-9362837301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9722042391/10000000000) ≤ Real.cos (121/512) ∧ Real.cos (121/512) ≤ (1215255299/1250000000)) ∧ ((2341344003/10000000000) ≤ Real.sin (121/512) ∧ Real.sin (121/512) ≤ (585336001/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((244071841/10000000000) ≤ Real.cos (3167/2048) ∧ Real.cos (3167/2048) ≤ (122035921/5000000000)) ∧ ((9997021003/10000000000) ≤ Real.sin (3167/2048) ∧ Real.sin (3167/2048) ≤ (2499255251/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1842964487/2000000000) ≤ Real.cos (5617/2048) ∧ Real.cos (5617/2048) ≤ (-4607411217/5000000000)) ∧ ((1942102437/5000000000) ≤ Real.sin (5617/2048) ∧ Real.sin (5617/2048) ≤ (31073639/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((741945527/5000000000) ≤ Real.cos (2489/512) ∧ Real.cos (2489/512) ≤ (296778211/2000000000)) ∧ ((-4944645269/5000000000) ≤ Real.sin (2489/512) ∧ Real.sin (2489/512) ≤ (-9889290537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((8901478867/10000000000) ≤ Real.cos (11899/2048) ∧ Real.cos (11899/2048) ≤ (2225369717/2500000000)) ∧ ((-284794841/625000000) ≤ Real.sin (11899/2048) ∧ Real.sin (11899/2048) ≤ (-911343491/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((572183693/625000000) ≤ Real.cos (53/128) ∧ Real.cos (53/128) ≤ (9154939089/10000000000)) ∧ ((4023318317/10000000000) ≤ Real.sin (53/128) ∧ Real.sin (53/128) ≤ (2011659159/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((636202467/2000000000) ≤ Real.cos (1277/1024) ∧ Real.cos (1277/1024) ≤ (198813271/625000000)) ∧ ((59253547/62500000) ≤ Real.sin (1277/1024) ∧ Real.sin (1277/1024) ≤ (9480567521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 33 64 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 32 64 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9956988051/10000000000) ≤ Real.cos (207/64) ∧ Real.cos (207/64) ≤ (-199139761/200000000)) ∧ ((-926492833/10000000000) ≤ Real.sin (207/64) ∧ Real.sin (207/64) ≤ (-28952901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-8123943563/10000000000) ≤ Real.cos (5159/2048) ∧ Real.cos (5159/2048) ≤ (-4061971781/5000000000)) ∧ ((5694418/9765625) ≤ Real.sin (5159/2048) ∧ Real.sin (5159/2048) ≤ (5831084033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((4913726553/5000000000) ≤ Real.cos (381/2048) ∧ Real.cos (381/2048) ≤ (9827453107/10000000000)) ∧ ((1849639273/10000000000) ≤ Real.sin (381/2048) ∧ Real.sin (381/2048) ≤ (924819637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((8629246653/10000000000) ≤ Real.cos (11783/2048) ∧ Real.cos (11783/2048) ≤ (4314623327/5000000000)) ∧ ((-1010665171/2000000000) ≤ Real.sin (11783/2048) ∧ Real.sin (11783/2048) ≤ (-2526662927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-161170379/10000000000) ≤ Real.cos (1625/1024) ∧ Real.cos (1625/1024) ≤ (-80585189/5000000000)) ∧ ((9998701121/10000000000) ≤ Real.sin (1625/1024) ∧ Real.sin (1625/1024) ≤ (4999350561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((3195065307/10000000000) ≤ Real.cos (10317/2048) ∧ Real.cos (10317/2048) ≤ (798766327/2500000000)) ∧ ((-4737920369/5000000000) ≤ Real.sin (10317/2048) ∧ Real.sin (10317/2048) ≤ (-9475840737/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9798330893/10000000000) ≤ Real.cos (103/512) ∧ Real.cos (103/512) ≤ (4899165447/5000000000)) ∧ ((249772137/1250000000) ≤ Real.sin (103/512) ∧ Real.sin (103/512) ≤ (1998177097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((605054421/10000000000) ≤ Real.cos (3093/2048) ∧ Real.cos (3093/2048) ≤ (302527211/5000000000)) ∧ ((9981678673/10000000000) ≤ Real.sin (3093/2048) ∧ Real.sin (3093/2048) ≤ (4990839337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-566265137/625000000) ≤ Real.cos (5539/2048) ∧ Real.cos (5539/2048) ≤ (-9060242191/10000000000)) ∧ ((33064519/78125000) ≤ Real.sin (5539/2048) ∧ Real.sin (5539/2048) ≤ (4232258433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-3943458523/5000000000) ≤ Real.cos (3895/1024) ∧ Real.cos (3895/1024) ≤ (-1577383409/2000000000)) ∧ ((-614788903/1000000000) ≤ Real.sin (3895/1024) ∧ Real.sin (3895/1024) ≤ (-6147889029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((217369929/2000000000) ≤ Real.cos (4937/1024) ∧ Real.cos (4937/1024) ≤ (543424823/5000000000)) ∧ ((-4970381219/5000000000) ≤ Real.sin (4937/1024) ∧ Real.sin (4937/1024) ≤ (-9940762437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((8707148303/10000000000) ≤ Real.cos (11815/2048) ∧ Real.cos (11815/2048) ≤ (544196769/625000000)) ∧ ((-2458941257/5000000000) ≤ Real.sin (11815/2048) ∧ Real.sin (11815/2048) ≤ (-4917882513/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-9974244733/10000000000) ≤ Real.cos (6581/2048) ∧ Real.cos (6581/2048) ≤ (-2493561183/2500000000)) ∧ ((-71724613/1000000000) ≤ Real.sin (6581/2048) ∧ Real.sin (6581/2048) ≤ (-717246129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-990736403/1250000000) ≤ Real.cos (5091/2048) ∧ Real.cos (5091/2048) ≤ (-7925891223/10000000000)) ∧ ((6097560849/10000000000) ≤ Real.sin (5091/2048) ∧ Real.sin (5091/2048) ≤ (121951217/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((2474109341/2500000000) ≤ Real.cos (295/2048) ∧ Real.cos (295/2048) ≤ (1979287473/2000000000)) ∧ ((358863439/2500000000) ≤ Real.sin (295/2048) ∧ Real.sin (295/2048) ≤ (1435453757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-155972763/156250000) ≤ Real.cos (1639/512) ∧ Real.cos (1639/512) ≤ (-9982256831/10000000000)) ∧ ((-297719899/5000000000) ≤ Real.sin (1639/512) ∧ Real.sin (1639/512) ≤ (-595439797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((834282307/1000000000) ≤ Real.cos (1459/256) ∧ Real.cos (1459/256) ≤ (8342823071/10000000000)) ∧ ((-5513374939/10000000000) ≤ Real.sin (1459/256) ∧ Real.sin (1459/256) ≤ (-2756687469/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((85902157/2000000000) ≤ Real.cos (3129/2048) ∧ Real.cos (3129/2048) ≤ (214755393/5000000000)) ∧ ((4995385883/5000000000) ≤ Real.sin (3129/2048) ∧ Real.sin (3129/2048) ≤ (9990771767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-9767991461/10000000000) ≤ Real.cos (1719/512) ∧ Real.cos (1719/512) ≤ (-488399573/500000000)) ∧ ((-2141574847/10000000000) ≤ Real.sin (1719/512) ∧ Real.sin (1719/512) ≤ (-1070787423/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((2559230441/10000000000) ≤ Real.cos (10181/2048) ∧ Real.cos (10181/2048) ≤ (1279615221/5000000000)) ∧ ((-9666971581/10000000000) ≤ Real.sin (10181/2048) ∧ Real.sin (10181/2048) ≤ (-483348579/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((396528889/400000000) ≤ Real.cos (135/1024) ∧ Real.cos (135/1024) ≤ (4956611113/5000000000)) ∧ ((1314543687/10000000000) ≤ Real.sin (135/1024) ∧ Real.sin (135/1024) ≤ (164317961/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((332254861/2500000000) ≤ Real.cos (23/16) ∧ Real.cos (23/16) ≤ (265803889/2000000000)) ∧ ((9911291909/10000000000) ≤ Real.sin (23/16) ∧ Real.sin (23/16) ≤ (991129191/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-2179173317/2500000000) ≤ Real.cos (5385/2048) ∧ Real.cos (5385/2048) ≤ (-8716693267/10000000000)) ∧ ((4900944651/10000000000) ≤ Real.sin (5385/2048) ∧ Real.sin (5385/2048) ≤ (1225236163/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-155718197/156250000) ≤ Real.cos (6603/2048) ∧ Real.cos (6603/2048) ≤ (-9965964607/10000000000)) ∧ ((-412173947/5000000000) ≤ Real.sin (6603/2048) ∧ Real.sin (6603/2048) ≤ (-824347893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((-4013011701/5000000000) ≤ Real.cos (5125/2048) ∧ Real.cos (5125/2048) ≤ (-8026023401/10000000000)) ∧ ((2982572227/5000000000) ≤ Real.sin (5125/2048) ∧ Real.sin (5125/2048) ≤ (1193028891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((1233014923/1250000000) ≤ Real.cos (169/1024) ∧ Real.cos (169/1024) ≤ (1972823877/2000000000)) ∧ ((410727157/2500000000) ≤ Real.sin (169/1024) ∧ Real.sin (169/1024) ≤ (1642908629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-79717971/80000000) ≤ Real.cos (3303/1024) ∧ Real.cos (3303/1024) ≤ (-4982373187/5000000000)) ∧ ((-167789117/2000000000) ≤ Real.sin (3303/1024) ∧ Real.sin (3303/1024) ≤ (-52434099/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((8490441941/10000000000) ≤ Real.cos (733/128) ∧ Real.cos (733/128) ≤ (4245220971/5000000000)) ∧ ((-5283218303/10000000000) ≤ Real.sin (733/128) ∧ Real.sin (733/128) ≤ (-2641609151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((131787577/10000000000) ≤ Real.cos (1595/1024) ∧ Real.cos (1595/1024) ≤ (65893789/5000000000)) ∧ ((2499782891/2500000000) ≤ Real.sin (1595/1024) ∧ Real.sin (1595/1024) ≤ (1999826313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-9695113641/10000000000) ≤ Real.cos (6941/2048) ∧ Real.cos (6941/2048) ≤ (-242377841/250000000)) ∧ ((-306307941/1250000000) ≤ Real.sin (6941/2048) ∧ Real.sin (6941/2048) ≤ (-2450463527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((575746911/2000000000) ≤ Real.cos (10249/2048) ∧ Real.cos (10249/2048) ≤ (719683639/2500000000)) ∧ ((-9576684571/10000000000) ≤ Real.sin (10249/2048) ∧ Real.sin (10249/2048) ≤ (-957668457/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((4930851099/5000000000) ≤ Real.cos (341/2048) ∧ Real.cos (341/2048) ≤ (9861702199/10000000000)) ∧ ((828678127/5000000000) ≤ Real.sin (341/2048) ∧ Real.sin (341/2048) ≤ (331471251/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((970107037/10000000000) ≤ Real.cos (1509/1024) ∧ Real.cos (1509/1024) ≤ (485053519/5000000000)) ∧ ((4976416691/5000000000) ≤ Real.sin (1509/1024) ∧ Real.sin (1509/1024) ≤ (9952833383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-8894753729/10000000000) ≤ Real.cos (2731/1024) ∧ Real.cos (2731/1024) ≤ (-138980527/156250000)) ∧ ((114245777/250000000) ≤ Real.sin (2731/1024) ∧ Real.sin (2731/1024) ≤ (4569831081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-507383827/625000000) ≤ Real.cos (7711/2048) ∧ Real.cos (7711/2048) ≤ (-8118141231/10000000000)) ∧ ((-2919579719/5000000000) ≤ Real.sin (7711/2048) ∧ Real.sin (7711/2048) ≤ (-5839159437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3518547393/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6953507917/10000000000) := imul_px (-3518547393/5000000000) (-6953507917/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-24002997/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-685869477/10000000000) := imul_px (-24002997/312500000) (-685869477/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1481452607/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3046492083/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-24002997/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-685869477/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-954668857/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4637400213/10000000000) := imul_px (-954668857/2000000000) (-4637400213/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (63856343/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1664143053/5000000000) := imul_nn (63856343/200000000) (1664143053/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1810439071/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-159090813/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1212360623/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2642416629/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (298589561/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (490413383/1000000000) := imul_nn (298589561/625000000) (490413383/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (95488979/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (539848761/5000000000) := imul_nn (95488979/1000000000) (539848761/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (593398781/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (33132257/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (844902759/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3722114151/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-444001827/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-269702941/625000000) := imul_px (-444001827/1000000000) (-269702941/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-646665737/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-13110879/250000000) := imul_px (-646665737/10000000000) (-13110879/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-294604873/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-250505339/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2732945299/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3197678991/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (431570757/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (901248629/2500000000) := imul_nn (431570757/1250000000) (901248629/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2015121747/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-931814149/5000000000) := imul_px (-2015121747/10000000000) (-931814149/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1979541691/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (65074329/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (11215993/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1334050693/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-227923623/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-111790347/10000000000) := imul_px (-227923623/10000000000) (-111790347/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (914945503/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (30226473/80000000) := imul_nn (914945503/2500000000) (30226473/80000000) hp7 hs7 (by norm_num)
  have hS7 : (437904517/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2491182813/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1094401391/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2556179909/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3383614077/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-810429277/2500000000) := imul_px (-3383614077/10000000000) (-810429277/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1134024977/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1552889/15625000) := imul_px (-1134024977/10000000000) (-1552889/15625000) hp8 hs8 (by norm_num)
  have hS8 : (-1631996009/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-150106859/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3243580587/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2059255429/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1080262223/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1223470841/10000000000) := imul_nn (1080262223/10000000000) (1223470841/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3140700621/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2996099831/10000000000) := imul_px (-3140700621/10000000000) (-2996099831/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-275866893/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (236468273/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (51439983/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1122411027/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2952725991/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3087391753/10000000000) := imul_nn (2952725991/10000000000) (3087391753/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (132401561/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (794422593/10000000000) := imul_nn (132401561/2000000000) (794422593/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (480198441/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3560328299/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (764887771/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (95841681/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (2258767/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (32102179/2500000000) := imul_nn (2258767/1250000000) (32102179/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (290160007/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1507777411/5000000000) := imul_nn (290160007/1000000000) (1507777411/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2419062341/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (737747403/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3666487841/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2466194221/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2681448371/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1268888989/5000000000) := imul_px (-2681448371/10000000000) (-1268888989/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (257409861/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1171940231/10000000000) := imul_nn (257409861/2500000000) (1171940231/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-26238603/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1150959037/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (939225457/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6104328673/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72169980070868874063/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (72169980070868874063/2048000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4009039/1048576) (4049841/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3935/1024) (20401/1048576) (by norm_num) hx13
  have hc13r : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7513849541/10000000000) := cos_encl2 _ (3935/1024) (isub (-3883161879/5000000000) (-7513849541/10000000000) (imul_py (-1910202431/2500000000) (-305574543/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-62757017/5000000000) (62757017/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1575330903/2500000000) := sin_encl2 _ (3935/1024) (iadd (-3299931209/5000000000) (-1575330903/2500000000) (imul_py (-6451203513/10000000000) (-6449982517/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29731781/2000000000) (29731781/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7513849541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1575330903/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-538497953/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-400419473/2000000000) := imul_px (-538497953/2500000000) (-400419473/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-7150287/39062500) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-839507321/5000000000) := imul_px (-7150287/39062500) (-839507321/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1208188921/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-106392291/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2865653813/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4425314031/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (928189451041976523/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1161515107197308899/32000000000000000) := imul_nn (928189451041976523/25600000000000000) (1161515107197308899/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1269099/262144) (1279637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2489/512) (5269/262144) (by norm_num) hx14
  have hc14r : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (841331117/5000000000) := cos_encl2 _ (2489/512) (isub (321205033/2500000000) (841331117/5000000000) (imul_nn (1483591311/10000000000) (296778211/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-198771179/10000000000) (198771179/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928733623/5000000000) := sin_encl2 _ (2489/512) (iadd (-4959558107/5000000000) (-4928733623/5000000000) (imul_py (-4944645269/5000000000) (-4943646461/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7456419/2500000000) (7456419/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (841331117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4928733623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (164755479/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (449710641/10000000000) := imul_nn (164755479/5000000000) (449710641/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2650996747/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2528091987/10000000000) := imul_px (-2650996747/10000000000) (-2528091987/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-521716721/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-401427687/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (107328533/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (474305511/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76196408508386462127/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37246268586265739/1000000000000000) := imul_nn (76196408508386462127/2048000000000000000) (37246268586265739/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3035285/524288) (3057003/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11899/2048) (10859/524288) (by norm_num) hx15
  have hc15r : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8995857139/10000000000) := cos_encl2 _ (11899/2048) (isub (1761038261/2000000000) (8995857139/10000000000) (imul_nn (1112446197/1250000000) (2225369717/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-94378271/10000000000) (94378271/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092843387/2500000000) := sin_encl2 _ (11899/2048) (iadd (-2370541993/5000000000) (-1092843387/2500000000) (imul_py (-284794841/625000000) (-2277870039/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-18436653/1000000000) (18436653/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8995857139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1092843387/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (272412183/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2322721643/10000000000) := imul_nn (272412183/1250000000) (2322721643/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-306035829/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-16905019/156250000) := imul_px (-306035829/2500000000) (-16905019/156250000) hp15 hs15 (by norm_num)
  have hS15 : (4621529/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (480323489/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-807589/8000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (203825207/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39006164438817148677/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2440571222752355049/64000000000000000) := imul_nn (39006164438817148677/1024000000000000000) (2440571222752355049/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (102981/262144) (114107/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (53/128) (5563/262144) (by norm_num) hx16
  have hc16r : (1813499639/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (369612743/400000000) := cos_encl2 _ (53/128) (isub (1813499639/2000000000) (369612743/400000000) (imul_nn (9152877681/10000000000) (9154939089/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-42689743/5000000000) (42689743/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (765626791/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2108798377/5000000000) := sin_encl2 _ (53/128) (iadd (765626791/2000000000) (2108798377/5000000000) (imul_nn (4022412391/10000000000) (2011659159/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-48569609/2500000000) (48569609/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1813499639/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (369612743/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (765626791/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2108798377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2170765277/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1155040373/5000000000) := imul_nn (2170765277/10000000000) (1155040373/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (91645789/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (263599923/2500000000) := imul_nn (91645789/1000000000) (263599923/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2263195857/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2115687351/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-2325709/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (46742513/250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (19929530965420825203/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (9975744184425087831/256000000000000000) := imul_nn (19929530965420825203/512000000000000000) (9975744184425087831/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1285023/1048576) (1330273/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1277/1024) (22625/1048576) (by norm_num) hx17
  have hc17r : (1487855387/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1692786709/5000000000) := cos_encl2 _ (1277/1024) (isub (1487855387/5000000000) (1692786709/5000000000) (imul_nn (198766991/625000000) (198813271/625000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-102280541/5000000000) (102280541/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4704862149/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9549203847/10000000000) := sin_encl2 _ (1277/1024) (iadd (4704862149/5000000000) (9549203847/10000000000) (imul_nn (592397539/625000000) (9480567521/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-34318163/5000000000) (34318163/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1487855387/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1692786709/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4704862149/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9549203847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (43153913/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (25660083/312500000) := imul_nn (43153913/625000000) (25660083/312500000) hp17 hc17 (by norm_num)
  have hi17 : (2183365009/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (579005877/2500000000) := imul_nn (2183365009/10000000000) (579005877/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (590731693/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2526248679/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2090336649/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1046431007/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-2526248679/10000000000) (-715339159/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (28718653463/10000000000) (5757005587/1000000000) hT hI17 (by norm_num)
  have e3 := icmul (733616521/625000000) (436221411/312500000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (118532091/31250000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (4381153919/625000000) := iadd (118532091/31250000) (4381153919/625000000) (iadd (1637025299/625000000) (3508711097/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10144908231/2500000000) (69491574991/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1046431007/5000000000) (-506253407/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (37117205153/10000000000) (9843099909/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1109870051/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (8616807963/2500000000) := isub (1109870051/5000000000) (8616807963/2500000000) (isub (20796069869/5000000000) (14316887401/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25660083/625000000) (-13377713/400000000) hM hr17 (by norm_num)
  have u2 := imul_nn (29996748661/10000000000) (15927185101/5000000000) hT hi17 (by norm_num)
  have hY := iadd (29586187333/10000000000) (31519927377/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (9486106641/10000000000) (11293644031/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-579005877/5000000000) (-528783713/5000000000) hM hi17 (by norm_num)
  have hYI := isub (10543674067/10000000000) (2490331157/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-947138748169/5000000000) (-118122484833/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (537261963/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-1555434169/100000000) (-26098930861/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (99544907/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-1555434169/100000000) (-25899841047/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (352926377/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-21935956061/500000000) (-805951563/19531250) hw hi17 (by norm_num)
  have hZI := isub (805951563/19531250) (439072047597/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21407837701/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (54670569013/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-991653699/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (15673854389/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21407837701/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (1/2) (33/64) (3521/256) (4069075/16777216) (21407837701/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (28137/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (28137/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9751541109720093129/1024000000000000000) := imul_nn (4870398664197911871/512000000000000000) (9751541109720093129/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3385793/1048576) (3397183/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (207/64) (5695/1048576) (by norm_num) hx2
  have hc2r : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951809251/10000000000) := cos_encl2 _ (207/64) (isub (-2490504999/2500000000) (-9951809251/10000000000) (imul_py (-9956988051/10000000000) (-2489210299/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1006389/2000000000) (1006389/2000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43620051/500000000) := sin_encl2 _ (207/64) (iadd (-49028549/500000000) (-43620051/500000000) (imul_py (-926492833/10000000000) (-926479167/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-54078147/10000000000) (54078147/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9951809251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-43620051/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3484166737/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1377240419/2000000000) := imul_px (-3484166737/5000000000) (-1377240419/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-342949803/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-120732413/2000000000) := imul_px (-342949803/5000000000) (-120732413/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1515833263/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (622759581/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-342949803/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-120732413/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30911653966279624863/2048000000000000000) := imul_nn (7719399246319926217/512000000000000000) (30911653966279624863/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2650283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5159/2048) (8875/1048576) (by norm_num) hx3
  have hc3r : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8074299097/10000000000) := cos_encl2 _ (5159/2048) (isub (-102166213/125000000) (-8074299097/10000000000) (imul_py (-8123943563/10000000000) (-4061826287/5000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-49353477/10000000000) (49353477/10000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5899843951/10000000000) := sin_encl2 _ (5159/2048) (iadd (5762115253/10000000000) (5899843951/10000000000) (imul_nn (5830875171/10000000000) (5831084033/10000000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-34379959/5000000000) (34379959/5000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8074299097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5899843951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1159636199/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2252185009/5000000000) := imul_px (-1159636199/2500000000) (-2252185009/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (200905203/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3348304891/10000000000) := imul_nn (200905203/625000000) (3348304891/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-160687827/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1390572113/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1264291821/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1372321413/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1950308221942769343/102400000000000000) := imul_nn (9740797328402358387/512000000000000000) (1950308221942769343/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (91979/524288) (103093/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (381/2048) (5557/524288) (by norm_num) hx4
  have hc4r : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923528843/5000000000) := cos_encl2 _ (381/2048) (isub (980729651/1000000000) (4923528843/5000000000) (imul_nn (9826901089/10000000000) (9827453107/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-19604579/10000000000) (19604579/10000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (195380179/1000000000) := sin_encl2 _ (381/2048) (iadd (1745372861/10000000000) (195380179/1000000000) (imul_nn (1849535377/10000000000) (924819637/5000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-26040629/2500000000) (26040629/2500000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4923528843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (195380179/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (469574817/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2409014641/5000000000) := imul_nn (469574817/1000000000) (2409014641/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (208921781/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (955968223/10000000000) := imul_nn (208921781/2500000000) (955968223/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (30888699/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3427457169/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1682135383/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3700611049/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4528475454218331363/204800000000000000) := imul_nn (22617430983423295851/1024000000000000000) (4528475454218331363/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3420689/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (13/4) (12817/1048576) (by norm_num) hx5
  have hc5r : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927329151/10000000000) := cos_encl2 _ (13/4) (isub (-2488630429/2500000000) (-9927329151/10000000000) (imul_py (-9941296761/10000000000) (-4970277053/5000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-2644991/2000000000) (2644991/2000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536569/16000000) := sin_encl2 _ (13/4) (iadd (-235052/1953125) (-1536569/16000000) (imul_py (-540975673/5000000000) (-1081870519/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-60757447/5000000000) (60757447/5000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9927329151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1536569/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2170621761/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-422186589/1000000000) := imul_px (-2170621761/5000000000) (-422186589/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-524840889/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-102104317/2500000000) := imul_px (-524840889/10000000000) (-102104317/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-626186811/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-794408721/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2839429877/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3292193781/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10082947237138965093/409600000000000000) := imul_nn (25179595821048731413/1024000000000000000) (10082947237138965093/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3009317/524288) (3023579/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11783/2048) (7131/524288) (by norm_num) hx6
  have hc6r : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8697978471/10000000000) := cos_encl2 _ (11783/2048) (isub (171194333/200000000) (8697978471/10000000000) (imul_nn (8628448467/10000000000) (4314623327/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-68731817/10000000000) (68731817/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616936179/1250000000) := sin_encl2 _ (11783/2048) (iadd (-1034138971/2000000000) (-616936179/1250000000) (imul_py (-1010665171/2000000000) (-78950913/156250000) pt60.2 hd6.1 (by norm_num)) (imul_px (-117369/10000000) (117369/10000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8697978471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-616936179/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3304200433/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (345290213/1000000000) := imul_nn (3304200433/10000000000) (345290213/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-128290609/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-952592649/5000000000) := imul_px (-128290609/625000000) (-952592649/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2051826811/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2658493409/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (786780133/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1387008483/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13688018465998602987/512000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (13688018465998602987/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1648521/1048576) (1679479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1625/1024) (15479/1048576) (by norm_num) hx7
  have hc7r : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13552743/10000000000) := cos_encl2 _ (1625/1024) (isub (-308770453/10000000000) (-13552743/10000000000) (imul_py (-161170379/10000000000) (-161152817/10000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-73800037/5000000000) (73800037/5000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500270077/2500000000) := sin_encl2 _ (1625/1024) (iadd (1249404063/1250000000) (2500270077/2500000000) (imul_nn (999761169/1000000000) (4999350561/5000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-1189593/5000000000) (1189593/5000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-13552743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2500270077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-113209339/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4820239/10000000000) := imul_px (-113209339/10000000000) (-4820239/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (444369629/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (229178277/625000000) := imul_nn (444369629/1250000000) (229178277/625000000) hp7 hs7 (by norm_num)
  have hS7 : (15145449/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (265367317/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (868347433/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1010772183/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58509246658270615599/2048000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (58509246658270615599/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3569969/1048576) (3603151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7005/2048) (16591/1048576) (by norm_num) hx8
  have hc8r : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76552527/80000000) := cos_encl2 _ (7005/2048) (isub (-2414340461/2500000000) (-76552527/80000000) (imul_py (-4806907781/5000000000) (-9612612157/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-21773141/5000000000) (21773141/5000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599731859/10000000000) := sin_encl2 _ (7005/2048) (iadd (-18151899/62500000) (-2599731859/10000000000) (imul_py (-1376095051/5000000000) (-2751845597/10000000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-76056869/5000000000) (76056869/5000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-76552527/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599731859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3305239473/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1585158921/5000000000) := imul_px (-3305239473/10000000000) (-1585158921/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-99400021/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-172262923/2000000000) := imul_px (-99400021/1000000000) (-172262923/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1366622001/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-8072573/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (669547391/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (41925463/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61823307932534292207/2048000000000000000) := imul_nn (7719399246323186513/256000000000000000) (61823307932534292207/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2632329/524288) (2649975/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10317/2048) (8823/524288) (by norm_num) hx9
  have hc9r : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (670905969/2000000000) := cos_encl2 _ (10317/2048) (isub (3035148349/10000000000) (670905969/2000000000) (imul_nn (1597306443/5000000000) (798766327/2500000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-159464537/10000000000) (159464537/10000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2355182671/2500000000) := sin_encl2 _ (10317/2048) (iadd (-9529609013/10000000000) (-2355182671/2500000000) (imul_py (-4737920369/5000000000) (-9474498959/10000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-2150731/400000000) (2150731/400000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (670905969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2355182671/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (11807239/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (67527489/625000000) := imul_nn (11807239/125000000) (67527489/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-1534666489/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1465929253/5000000000) := imul_px (-1534666489/5000000000) (-1465929253/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-422042881/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (35237197/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (278403977/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (630343897/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32393918380799285253/1024000000000000000) := imul_nn (3235822831183217483/102400000000000000) (32393918380799285253/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (192495/1048576) (229393/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (103/512) (18449/1048576) (by norm_num) hx10
  have hc10r : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9833487497/10000000000) := cos_encl2 _ (103/512) (isub (97616577/100000000) (9833487497/10000000000) (imul_nn (9796814303/10000000000) (4899165447/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-35156603/10000000000) (35156603/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085286119/5000000000) := sin_encl2 _ (103/512) (iadd (456368169/2500000000) (1085286119/5000000000) (imul_nn (1997867817/10000000000) (1998177097/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-172395141/10000000000) (172395141/10000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9833487497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1085286119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (114903513/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2999734233/10000000000) := imul_nn (114903513/400000000) (2999734233/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (134296621/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (132427887/2000000000) := imul_nn (134296621/2500000000) (132427887/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (153159059/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (712705877/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (815590461/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1922827229/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67469579290752863031/2048000000000000000) := imul_nn (16848811134311170001/512000000000000000) (67469579290752863031/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (801429/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/2048) (9621/524288) (by norm_num) hx11
  have hc11r : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788224227/10000000000) := cos_encl2 _ (3093/2048) (isub (421782741/10000000000) (788224227/10000000000) (imul_nn (302476273/5000000000) (302527211/5000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-36633961/2000000000) (36633961/2000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992781787/10000000000) := sin_encl2 _ (3093/2048) (iadd (9968894921/10000000000) (9992781787/10000000000) (imul_nn (4989999017/5000000000) (4990839337/5000000000) pt75.2 hd11.1 (by norm_num)) (imul_px (-11103113/10000000000) (11103113/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788224227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9992781787/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (117990951/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (228919037/10000000000) := imul_nn (117990951/10000000000) (228919037/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (348591611/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2902141169/10000000000) := imul_nn (348591611/1250000000) (2902141169/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (513707179/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1896224211/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3604323349/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2412484199/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (34920393149457596339/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69917818405110082341/2048000000000000000) := imul_nn (34920393149457596339/1024000000000000000) (69917818405110082341/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (351999/131072) (356993/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (5539/2048) (2497/131072) (by norm_num) hx12
  have hc12r : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56112319/62500000) := cos_encl2 _ (5539/2048) (isub (-9140869247/10000000000) (-56112319/62500000) (imul_py (-566265137/625000000) (-1811719619/2000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-16125411/2000000000) (16125411/2000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4404861467/10000000000) := sin_encl2 _ (5539/2048) (iadd (4058887401/10000000000) (4404861467/10000000000) (imul_nn (846298087/2000000000) (4232258433/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-86301517/5000000000) (86301517/5000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56112319/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4404861467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1269126367/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-599518947/2500000000) := imul_px (-1269126367/5000000000) (-599518947/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (43366233/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (30578743/250000000) := imul_nn (43366233/400000000) (30578743/250000000) hp12 hs12 (by norm_num)
  have hS12 : (30283161/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (697186317/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2344239587/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3024059059/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (36045233320393797747/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7216998007092039291/204800000000000000) := imul_nn (36045233320393797747/1024000000000000000) (7216998007092039291/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967909/1048576) (4009051/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3895/1024) (20571/1048576) (by norm_num) hx13
  have hc13r : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764789837/10000000000) := cos_encl2 _ (3895/1024) (isub (-1601505309/2000000000) (-7764789837/10000000000) (imul_py (-3943458523/5000000000) (-985674917/1250000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-120609499/10000000000) (120609499/10000000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2995990079/5000000000) := sin_encl2 _ (3895/1024) (iadd (-157565371/250000000) (-2995990079/5000000000) (imul_py (-614788903/1000000000) (-384169123/625000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-15472581/1000000000) (15472581/1000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7764789837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2995990079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1066821051/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-496920713/2500000000) := imul_px (-1066821051/5000000000) (-496920713/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-839680287/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-153386717/1000000000) := imul_px (-839680287/5000000000) (-153386717/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2103358941/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-296655109/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (15045593/50000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1128562737/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (463583408163375487/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9281894510426208603/256000000000000000) := imul_nn (463583408163375487/12800000000000000) (9281894510426208603/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5034315/1048576) (5076661/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4937/1024) (21173/1048576) (by norm_num) hx14
  have hc14r : (221475687/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (20118359/156250000) := cos_encl2 _ (4937/1024) (isub (221475687/2500000000) (20118359/156250000) (imul_nn (543314039/5000000000) (543424823/5000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-20072533/1000000000) (20072533/1000000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4981354133/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916790071/10000000000) := sin_encl2 _ (4937/1024) (iadd (-4981354133/5000000000) (-9916790071/10000000000) (imul_py (-4970381219/5000000000) (-9938735899/10000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-5486457/2500000000) (5486457/2500000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (221475687/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (20118359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4981354133/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9916790071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (8720979/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (330217863/10000000000) := imul_nn (8720979/400000000) (330217863/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2555085559/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1220282339/5000000000) := imul_px (-2555085559/10000000000) (-1220282339/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-942667233/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-52618471/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (454033041/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (207368627/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (38056229476076161363/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (297642220736086083/8000000000000000) := imul_nn (38056229476076161363/1024000000000000000) (297642220736086083/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1506897/262144) (1517743/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (11815/2048) (5423/262144) (by norm_num) hx15
  have hc15r : (8603548419/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1101110631/1250000000) := cos_encl2 _ (11815/2048) (isub (8603548419/10000000000) (1101110631/1250000000) (imul_nn (8705285163/10000000000) (544196769/625000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-12717093/1250000000) (12717093/1250000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-5098008191/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1184176129/2500000000) := sin_encl2 _ (11815/2048) (iadd (-5098008191/10000000000) (-1184176129/2500000000) (imul_py (-2458941257/5000000000) (-4916830193/10000000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-180125677/10000000000) (180125677/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (8603548419/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1101110631/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-5098008191/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1184176129/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2041168531/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2180214297/10000000000) := imul_nn (2041168531/10000000000) (2180214297/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-315441463/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1123770301/10000000000) := imul_px (-315441463/2500000000) (-1123770301/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (31166813/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (958560971/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-807732811/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (949915969/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-928605941/10000000000) (-73047217/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5548627467/5000000000) (13050676573/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (6123505593/2000000000) (6540642891/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1859166709/1000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (45680843811/10000000000) := iadd (1859166709/1000000000) (45680843811/10000000000) (iadd (-96206887/80000000) (3244407339/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2138609487/10000000000) (1053555861/400000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-115028887/2500000000) (391245581/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-946324389/500000000) (-3371310903/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (18603918421/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (45725499853/10000000000) := isub (18603918421/10000000000) (45725499853/10000000000) (isub (873681953/5000000000) (26799012073/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1056041301/10000000000) (-239199437/2500000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4333777561/2500000000) (-481944093/312500000) hT hi15 (by norm_num)
  have hY := iadd (-3678230309/2000000000) (-4094752181/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28012247427/10000000000) (7488365439/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (16461479/312500000) (122233567/2000000000) hM hi15 (by norm_num)
  have hYI := isub (3425134949/1250000000) (7356673607/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1890111124517/10000000000) (-188579796791/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4288635253/10000000000) (4293365479/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-20604236483/500000000) (-48115393349/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1083444391/10000000000) (-120486023/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-413168174051/10000000000) (-96351272721/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (875382731/10000000000) (11700571/62500000) hwi hr15 (by norm_num)
  have g4 := imul_nx (105960187501/5000000000) (238487767341/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-23761238461/1000000000) (-105024141821/5000000000) g3 g4 (by norm_num)
  have hPR2 : (24485792707/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (52735280191/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2570502403/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (7714506287/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24485792707/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2570502403/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (33/64) (17/32) (28137/2048) (2076195/8388608) (24485792707/10000000000) (2570502403/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6961291389/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6878604551/10000000000) := imul_px (-6961291389/10000000000) (-6878604551/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-189955499/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-678481273/10000000000) := imul_px (-189955499/2500000000) (-678481273/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3038708611/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3121395449/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-189955499/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-678481273/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4692105113/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4558474813/10000000000) := imul_px (-4692105113/10000000000) (-4558474813/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (784619393/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3271640871/10000000000) := imul_nn (784619393/2500000000) (3271640871/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-826698251/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-359269841/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (297331947/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1296579799/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4675062343/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2399524357/5000000000) := imul_nn (4675062343/10000000000) (2399524357/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (934428451/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (105656191/1000000000) := imul_nn (934428451/10000000000) (105656191/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3021665841/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (67239387/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3313084027/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (912430377/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4329755183/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4208082289/10000000000) := imul_px (-4329755183/10000000000) (-4208082289/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-78825811/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-255705673/5000000000) := imul_px (-78825811/1250000000) (-255705673/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-654044671/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-846112939/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2682477539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1569155081/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1678623821/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3505468197/10000000000) := imul_nn (1678623821/5000000000) (3505468197/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-244936059/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-113261079/625000000) := imul_px (-244936059/1250000000) (-113261079/625000000) hp6 hs6 (by norm_num)
  have hS6 : (20491583/100000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1329677629/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (722989067/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (663066449/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-221097949/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-54221259/5000000000) := imul_px (-221097949/10000000000) (-54221259/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (710036221/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3665159349/10000000000) := imul_nn (710036221/2000000000) (3665159349/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1828060351/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (127545637/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1068292543/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4991292247/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3275443163/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-784520567/2500000000) := imul_px (-3275443163/10000000000) (-784520567/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-13722141/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-240519121/2500000000) := imul_px (-13722141/125000000) (-240519121/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-361845703/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-73396191/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (793849723/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4029215763/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1043804311/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1182179963/10000000000) := imul_nn (1043804311/10000000000) (1182179963/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-47417269/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-22617063/78125000) := imul_px (-47417269/156250000) (-22617063/78125000) hp9 hs9 (by norm_num)
  have hS9 : (-403578501/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (119002087/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (35173419/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1134231699/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (712095287/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1489144191/5000000000) := imul_nn (712095287/2500000000) (1489144191/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (638613457/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (766348999/10000000000) := imul_nn (638613457/10000000000) (766348999/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2444802647/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3573298817/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (779307133/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (950290349/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (27849/16000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (61843321/5000000000) := imul_nn (27849/16000000) (61843321/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2794896751/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (72616537/250000000) := imul_nn (2794896751/10000000000) (72616537/250000000) hp11 hs11 (by norm_num)
  have hS11 : (153888017/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3696985459/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (893550971/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2402621089/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-257933153/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-19071351/78125000) := imul_px (-257933153/1000000000) (-19071351/78125000) hp12 hc12 (by norm_num)
  have hi12 : (990428151/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (563654781/5000000000) := imul_nn (990428151/10000000000) (563654781/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-58561629/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1255852531/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (912926407/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (296627587/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (72169980070868874063/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (72169980070868874063/2048000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4009039/1048576) (4049841/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3935/1024) (20401/1048576) (by norm_num) hx13
  have hc13r : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7513849541/10000000000) := cos_encl2 _ (3935/1024) (isub (-3883161879/5000000000) (-7513849541/10000000000) (imul_py (-1910202431/2500000000) (-305574543/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-62757017/5000000000) (62757017/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1575330903/2500000000) := sin_encl2 _ (3935/1024) (iadd (-3299931209/5000000000) (-1575330903/2500000000) (imul_py (-6451203513/10000000000) (-6449982517/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29731781/2000000000) (29731781/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7513849541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1575330903/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-517343129/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1923445477/10000000000) := imul_px (-517343129/2500000000) (-1923445477/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-54955111/312500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1613054977/10000000000) := imul_px (-54955111/312500000) (-1613054977/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1093247887/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-333796473/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2806068483/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4319496763/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (928189451041976523/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1161515107197308899/32000000000000000) := imul_nn (928189451041976523/25600000000000000) (1161515107197308899/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1269099/262144) (1279637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2489/512) (5269/262144) (by norm_num) hx14
  have hc14r : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (841331117/5000000000) := cos_encl2 _ (2489/512) (isub (321205033/2500000000) (841331117/5000000000) (imul_nn (1483591311/10000000000) (296778211/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-198771179/10000000000) (198771179/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928733623/5000000000) := sin_encl2 _ (2489/512) (iadd (-4959558107/5000000000) (-4928733623/5000000000) (imul_py (-4944645269/5000000000) (-4943646461/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7456419/2500000000) (7456419/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (841331117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4928733623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (316199759/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (4315439/100000000) := imul_nn (316199759/10000000000) (4315439/100000000) hp14 hc14 (by norm_num)
  have hi14 : (-1271952863/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-606491269/2500000000) := imul_px (-1271952863/5000000000) (-606491269/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-374059203/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-118024523/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (262162757/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1893531687/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (76196408508386462127/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37246268586265739/1000000000000000) := imul_nn (76196408508386462127/2048000000000000000) (37246268586265739/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3035285/524288) (3057003/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11899/2048) (10859/524288) (by norm_num) hx15
  have hc15r : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8995857139/10000000000) := cos_encl2 _ (11899/2048) (isub (1761038261/2000000000) (8995857139/10000000000) (imul_nn (1112446197/1250000000) (2225369717/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-94378271/10000000000) (94378271/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092843387/2500000000) := sin_encl2 _ (11899/2048) (iadd (-2370541993/5000000000) (-1092843387/2500000000) (imul_py (-284794841/625000000) (-2277870039/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-18436653/1000000000) (18436653/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8995857139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1092843387/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2089007759/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1113245107/5000000000) := imul_nn (2089007759/10000000000) (1113245107/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1173426493/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-25927413/250000000) := imul_px (-1173426493/10000000000) (-25927413/250000000) hp15 hs15 (by norm_num)
  have hS15 : (3417371/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (124402573/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-113907967/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (856435167/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp90 rp91 h1 h2
  have hx16r : (39006164438817148677/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2440571222752355049/64000000000000000) := imul_nn (39006164438817148677/1024000000000000000) (2440571222752355049/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (102981/262144) (114107/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (53/128) (5563/262144) (by norm_num) hx16
  have hc16r : (1813499639/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (369612743/400000000) := cos_encl2 _ (53/128) (isub (1813499639/2000000000) (369612743/400000000) (imul_nn (9152877681/10000000000) (9154939089/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-42689743/5000000000) (42689743/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (765626791/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2108798377/5000000000) := sin_encl2 _ (53/128) (iadd (765626791/2000000000) (2108798377/5000000000) (imul_nn (4022412391/10000000000) (2011659159/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-48569609/2500000000) (48569609/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1813499639/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (369612743/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (765626791/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2108798377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2078731653/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2212141349/10000000000) := imul_nn (2078731653/10000000000) (2212141349/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (219400739/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1009696809/10000000000) := imul_nn (219400739/2500000000) (1009696809/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2297443397/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4202582517/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-1683039/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (233266497/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-2035625907/10000000000) (-8413489/78125000) hM hS16 (by norm_num)
  have e2 := imul_px (-462967213/10000000000) (25666604249/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2078731653/625000000) (2212141349/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1922569583/625000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (59983939241/10000000000) := iadd (1922569583/625000000) (59983939241/10000000000) (iadd (-15616207/62500000) (24589677657/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15782022671/5000000000) (57801925947/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-225976919/2500000000) (16304441/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (219400739/156250000) (1009696809/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15392591957/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (44664186327/10000000000) := isub (15392591957/10000000000) (44664186327/10000000000) (isub (31547740901/10000000000) (58705833623/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-535752983/5000000000) (-487202731/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (753574047/625000000) (3471818813/2500000000) hT hi16 (by norm_num)
  have hY := iadd (5492839393/5000000000) (1291286979/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28559215097/10000000000) (15212792363/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-122267973/2500000000) (-82275277/2000000000) hM hi16 (by norm_num)
  have hYI := isub (14485295741/5000000000) (15457328309/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-947136306763/5000000000) (-377990974903/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2146682739/5000000000) (8596191407/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-209519938733/5000000000) (-392870902039/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (376787023/10000000000) (54247169/625000000) hwi hi16 (by norm_num)
  have hZ := iadd (-418663090443/10000000000) (-78400589467/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (892475471/10000000000) (950799523/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-95632050663/5000000000) (-82931499229/5000000000) hw hi16 (by norm_num)
  have hZI := isub (166755473929/10000000000) (48291425093/2500000000) g3 g4 (by norm_num)
  have hPR2 : (22124141503/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (52449417831/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (803781741/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (31184961943/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22124141503/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (803781741/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (33/64) (17/32) (3521/256) (2008241/8388608) (22124141503/10000000000) (803781741/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (28075/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (28075/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (389202141884908291/40960000000000000) := imul_nn (2429827441449623577/256000000000000000) (389202141884908291/40960000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3363765/1048576) (3375179/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6581/2048) (5707/1048576) (by norm_num) hx2
  have hc2r : (-9978148431/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246274163/1250000000) := cos_encl2 _ (6581/2048) (isub (-9978148431/10000000000) (-1246274163/1250000000) (imul_py (-9974244733/10000000000) (-4987048501/5000000000) pt92.1 hd2.1 (by norm_num)) (imul_nx (-1951849/5000000000) (1951849/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-192883037/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662949487/10000000000) := sin_encl2 _ (6581/2048) (iadd (-192883037/2500000000) (-662949487/10000000000) (imul_py (-71724613/1000000000) (-143447101/2000000000) pt92.2 hd2.1 (by norm_num)) (imul_nx (-27143009/5000000000) (27143009/5000000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9978148431/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246274163/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-192883037/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-662949487/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6742608/9765625) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1706151951/2500000000) := imul_px (-6742608/9765625) (-1706151951/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-533865597/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-453789621/10000000000) := imul_px (-533865597/10000000000) (-453789621/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3023017/9765625) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (793848049/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-533865597/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-453789621/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1233741600175285877/81920000000000000) := imul_nn (3851185377922792479/256000000000000000) (1233741600175285877/81920000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2615525/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5091/2048) (8933/1048576) (by norm_num) hx3
  have hc3r : (-3988918699/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873657433/10000000000) := cos_encl2 _ (5091/2048) (isub (-3988918699/5000000000) (-7873657433/10000000000) (imul_py (-990736403/1250000000) (-7925603607/10000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-25973087/5000000000) (25973087/5000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6029817543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3082541443/5000000000) := sin_encl2 _ (5091/2048) (iadd (6029817543/10000000000) (3082541443/5000000000) (imul_nn (6097339579/10000000000) (121951217/200000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-16880509/2500000000) (16880509/2500000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3988918699/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873657433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6029817543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3082541443/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2225279889/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2158841359/5000000000) := imul_px (-2225279889/5000000000) (-2158841359/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3306575021/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3439286683/10000000000) := imul_nn (3306575021/10000000000) (3439286683/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-135499037/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-571145261/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (173294339/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1492748531/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (77840428376931797/4096000000000000) := imul_nn (4859654882902507269/256000000000000000) (77840428376931797/4096000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8747/65536) (10133/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (295/2048) (693/65536) (by norm_num) hx4
  have hc4r : (2470176273/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911616343/10000000000) := cos_encl2 _ (295/2048) (isub (2470176273/2500000000) (9911616343/10000000000) (imul_nn (989588407/1000000000) (1979287473/2000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-7589489/5000000000) (7589489/5000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3326813/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1540102059/10000000000) := sin_encl2 _ (295/2048) (iadd (3326813/25000000) (1540102059/10000000000) (imul_nn (717686751/5000000000) (1435453757/10000000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-52324151/5000000000) (52324151/5000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2470176273/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9911616343/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3326813/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1540102059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4629522769/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4745699617/10000000000) := imul_nn (4629522769/10000000000) (4745699617/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (311750151/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (368701809/5000000000) := imul_nn (311750151/5000000000) (368701809/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3274532399/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (720681819/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1698104863/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (93072517/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (180739877566449377/8192000000000000) := imul_nn (11283769204068933837/512000000000000000) (180739877566449377/8192000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3343827/1048576) (3369517/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1639/512) (12845/1048576) (by norm_num) hx5
  have hc5r : (-4994775469/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7979371/8000000) := cos_encl2 _ (1639/512) (isub (-4994775469/5000000000) (-7979371/8000000) (imul_py (-155972763/156250000) (-623844241/625000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-3647053/5000000000) (3647053/5000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-89715239/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236556503/5000000000) := sin_encl2 _ (1639/512) (iadd (-89715239/1250000000) (-236556503/5000000000) (imul_py (-297719899/5000000000) (-7442439/125000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-61141057/5000000000) (61141057/5000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4994775469/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7979371/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-89715239/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236556503/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-424833037/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4136464299/10000000000) := imul_px (-424833037/1000000000) (-4136464299/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-152615459/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-196207451/10000000000) := imul_px (-152615459/5000000000) (-196207451/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-973797971/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-133263801/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (386372351/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3526693229/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (402429176788821047/16384000000000000) := imul_nn (12562025638751345331/512000000000000000) (402429176788821047/16384000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (2995147/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1459/256) (7115/524288) (by norm_num) hx6
  have hc6r : (8267234007/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (84176439/100000000) := cos_encl2 _ (1459/256) (isub (8267234007/10000000000) (84176439/100000000) (imul_nn (2085513709/2500000000) (8342823071/10000000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-74820829/10000000000) (74820829/10000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2813296801/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2699824293/5000000000) := sin_encl2 _ (1459/256) (iadd (-2813296801/5000000000) (-2699824293/5000000000) (imul_py (-5513374939/10000000000) (-5512867249/10000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-113218663/10000000000) (113218663/10000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267234007/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (84176439/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2813296801/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2699824293/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (19394947/62500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (25994883/80000000) := imul_nn (19394947/62500000) (25994883/80000000) hp6 hc6 (by norm_num)
  have hi6 : (-2171965281/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2026813767/10000000000) := imul_px (-2171965281/10000000000) (-2026813767/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2129393549/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2716305171/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (919013527/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (749939731/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (546314274347529273/20480000000000000) := imul_nn (13642776055020251169/512000000000000000) (546314274347529273/20480000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (396597/262144) (404427/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3129/2048) (3915/262144) (by norm_num) hx7
  have hc7r : (140127653/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (115743673/2000000000) := cos_encl2 _ (3129/2048) (isub (140127653/5000000000) (115743673/2000000000) (imul_nn (85892577/2000000000) (214755393/5000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-149207579/10000000000) (149207579/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4991621523/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997186313/10000000000) := sin_encl2 _ (3129/2048) (iadd (4991621523/5000000000) (9997186313/10000000000) (imul_nn (1248707199/1250000000) (9990771767/10000000000) pt107.2 hd7.1 (by norm_num)) (imul_px (-3207273/5000000000) (3207273/5000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (140127653/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (115743673/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4991621523/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997186313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (9669203/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (102915097/5000000000) := imul_nn (9669203/1000000000) (102915097/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3444359567/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1777827457/5000000000) := imul_nn (3444359567/10000000000) (1777827457/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2226085579/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (584427073/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2181686547/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (631941797/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2335212851307456421/81920000000000000) := imul_nn (14578964648710774911/512000000000000000) (2335212851307456421/81920000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3503883/1048576) (3537141/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1719/512) (16629/1048576) (by norm_num) hx8
  have hc8r : (-2450488487/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9732800663/10000000000) := cos_encl2 _ (1719/512) (isub (-2450488487/2500000000) (-9732800663/10000000000) (imul_py (-9767991461/10000000000) (-195335263/200000000) pt110.1 hd8.1 (by norm_num)) (imul_nx (-33962487/10000000000) (33962487/10000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2296482007/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993199193/5000000000) := sin_encl2 _ (1719/512) (iadd (-2296482007/10000000000) (-993199193/5000000000) (imul_py (-2141574847/10000000000) (-1070652773/5000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-3872679/250000000) (3872679/250000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2450488487/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9732800663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2296482007/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-993199193/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3247478683/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-12193273/39062500) := imul_px (-3247478683/10000000000) (-12193273/39062500) hp8 hc8 (by norm_num)
  have hi8 : (-760845889/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-159268099/2500000000) := imul_px (-760845889/10000000000) (-159268099/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-63837069/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-199342523/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (720505441/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (220923099/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2467483200349575653/81920000000000000) := imul_nn (3851185377924419031/128000000000000000) (2467483200349575653/81920000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2597571/524288) (2615101/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10181/2048) (8765/524288) (by norm_num) hx9
  have hc9r : (1198630617/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2720842011/10000000000) := cos_encl2 _ (10181/2048) (isub (1198630617/5000000000) (2720842011/10000000000) (imul_nn (2558872803/10000000000) (1279615221/5000000000) pt113.1 hd9.1 (by norm_num)) (imul_nx (-161611569/10000000000) (161611569/10000000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1213719571/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9622835689/10000000000) := sin_encl2 _ (10181/2048) (iadd (-1213719571/1250000000) (-9622835689/10000000000) (imul_py (-9666971581/10000000000) (-2416405169/2500000000) pt113.2 hd9.1 (by norm_num)) (imul_px (-42784987/10000000000) (42784987/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1198630617/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2720842011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1213719571/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9622835689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (90110167/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (423381779/5000000000) := imul_nn (90110167/1250000000) (423381779/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-604362031/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2893686577/10000000000) := imul_px (-604362031/2000000000) (-2893686577/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-37563971/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (129484207/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (11614341/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1524775403/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1292901529716657687/40960000000000000) := imul_nn (1614342408697469421/51200000000000000) (1292901529716657687/40960000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (59871/524288) (78369/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (135/1024) (9249/524288) (by norm_num) hx10
  have hc10r : (9888489737/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (496820609/500000000) := cos_encl2 _ (135/1024) (isub (9888489737/10000000000) (496820609/500000000) (imul_nn (9911679691/10000000000) (4956611113/5000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-11594977/5000000000) (11594977/5000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (284864829/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1489423511/10000000000) := sin_encl2 _ (135/1024) (iadd (284864829/2500000000) (1489423511/10000000000) (imul_nn (1314339139/10000000000) (164317961/1250000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-174879823/10000000000) (174879823/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9888489737/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (496820609/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (284864829/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1489423511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1403539793/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (365502029/1250000000) := imul_nn (1403539793/5000000000) (365502029/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (161731117/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (438296887/10000000000) := imul_nn (161731117/5000000000) (438296887/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1253283909/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3571437267/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (226044821/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (196307229/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (8405821878791404887/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2692836391353572349/81920000000000000) := imul_nn (8405821878791404887/256000000000000000) (2692836391353572349/81920000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (11627/8192) (11925/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (23/16) (149/8192) (by norm_num) hx11
  have hc11r : (1148528309/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (754645373/5000000000) := cos_encl2 _ (23/16) (isub (1148528309/10000000000) (754645373/5000000000) (imul_nn (132879961/1000000000) (265803889/2000000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-180271301/10000000000) (180271301/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4942739819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (39741859/40000000) := sin_encl2 _ (23/16) (iadd (4942739819/5000000000) (39741859/40000000) (imul_nn (4954826239/5000000000) (991129191/1000000000) pt119.2 hd11.1 (by norm_num)) (imul_px (-604321/250000000) (604321/250000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1148528309/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (754645373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4942739819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (39741859/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (154739007/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (3377717/80000000) := imul_nn (154739007/5000000000) (3377717/80000000) hp11 hc11 (by norm_num)
  have hi11 : (532740653/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2779383979/10000000000) := imul_nn (532740653/2000000000) (2779383979/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (352005729/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (998412973/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3567882549/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4742456269/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp123 rp124 h1 h2
  have hx12r : (17421680521657098693/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2790550167712926839/81920000000000000) := imul_nn (17421680521657098693/512000000000000000) (2790550167712926839/81920000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2737177/1048576) (2777063/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5385/2048) (19943/1048576) (by norm_num) hx12
  have hc12r : (-8809904957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724381009/2000000000) := cos_encl2 _ (5385/2048) (isub (-8809904957/10000000000) (-1724381009/2000000000) (imul_py (-2179173317/2500000000) (-4357558367/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_px (-93211689/10000000000) (93211689/10000000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (295892147/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266682137/2500000000) := sin_encl2 _ (5385/2048) (iadd (295892147/625000000) (1266682137/2500000000) (imul_nn (612507281/1250000000) (1225236163/2500000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-20722987/1250000000) (20722987/1250000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8809904957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1724381009/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (295892147/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1266682137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1176593423/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-443053013/2000000000) := imul_px (-1176593423/5000000000) (-443053013/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (48655941/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1353358411/10000000000) := imul_nn (48655941/400000000) (1353358411/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (231429493/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1778386827/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2392140537/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (152395367/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (17982859945156259589/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (288043812843030889/8192000000000000) := imul_nn (17982859945156259589/512000000000000000) (288043812843030889/8192000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3886515/1048576) (3927629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7631/2048) (20557/1048576) (by norm_num) hx13
  have hc13r : (-8448154721/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4115103817/5000000000) := cos_encl2 _ (7631/2048) (isub (-8448154721/10000000000) (-4115103817/5000000000) (imul_py (-8339982533/10000000000) (-4169189911/5000000000) pt125.1 hd13.1 (by norm_num)) (imul_nx (-27043047/2500000000) (27043047/2500000000) pt125.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2840586771/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1338276943/2500000000) := sin_encl2 _ (7631/2048) (iadd (-2840586771/5000000000) (-1338276943/2500000000) (imul_py (-1379417707/2500000000) (-2758305243/5000000000) pt125.2 hd13.1 (by norm_num)) (imul_nx (-81751357/5000000000) (81751357/5000000000) pt125.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8448154721/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4115103817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2840586771/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1338276943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1081308843/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-2024057057/10000000000) := imul_px (-1081308843/5000000000) (-2024057057/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1454306507/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-329122789/2500000000) := imul_px (-1454306507/10000000000) (-329122789/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-16997587/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-24567023/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3329974567/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1194830881/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (55659661/5000000000) (796761891/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (9119707691/2000000000) (3275866893/500000000) hT hI13 (by norm_num)
  have e3 := icmul (-14057014959/5000000000) (-26312741741/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (17595827859/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (4000135801/1000000000) := iadd (17595827859/10000000000) (4000135801/1000000000) (iadd (45709857777/10000000000) (66314099751/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-46602271/20000000) (-3364050747/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1120153951/5000000000) (-60355789/400000000) hM hI13 (by norm_num)
  have f3 := icmul (-18905984591/10000000000) (-4278596257/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-4677855747/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (8891120873/5000000000) := isub (-4677855747/10000000000) (8891120873/5000000000) (isub (-871689631/400000000) (-224748569/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (917150853/10000000000) (1013727041/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-19936355071/10000000000) (-18027186513/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-9509602109/5000000000) (-1063341217/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29646236101/10000000000) (-27716140677/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (119307011/2000000000) (10651659/156250000) hM hi13 (by norm_num)
  have hYI := isub (-30327942277/10000000000) (-7078168933/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1881792128087/10000000000) (-1877488136291/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8558349609/10000000000) (803232193/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (380014311169/10000000000) (203479846879/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-233629161/1250000000) (-1126699157/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (378145277881/10000000000) (405832994601/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-555866927/2000000000) (-216532349/1250000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (61792413173/2500000000) (27367025367/1000000000) hw hi13 (by norm_num)
  have hZI := isub (-55289917661/2000000000) (-62225477871/2500000000) g3 g4 (by norm_num)
  have hPR2 : (14263282893/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (2084498147/400000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7706369373/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (7837671953/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14263282893/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7706369373/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (35/64) (28075/2048) (4294749/16777216) (14263282893/5000000000) (7706369373/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28075/2048) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28075/2048) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp93 rp94 h1 h2
  have hx2r : (389202141883886361/40960000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (389202141883886361/40960000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (421897/131072) (423287/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6603/2048) (695/131072) (by norm_num) hx2
  have hc2r : (-1994067131/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961453459/10000000000) := cos_encl2 _ (6603/2048) (isub (-1994067131/2000000000) (-9961453459/10000000000) (imul_py (-155718197/156250000) (-4982912253/5000000000) pt128.1 hd2.1 (by norm_num)) (imul_nx (-4371047/10000000000) (4371047/10000000000) pt128.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-219297929/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-385746241/5000000000) := sin_encl2 _ (6603/2048) (iadd (-219297929/2500000000) (-385746241/5000000000) (imul_py (-412173947/5000000000) (-51521019/625000000) pt128.2 hd2.1 (by norm_num)) (imul_nx (-26421911/5000000000) (26421911/5000000000) pt128.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1994067131/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9961453459/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-219297929/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-385746241/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3449512251/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6818625371/10000000000) := imul_px (-3449512251/5000000000) (-6818625371/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-606977273/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-105617483/2000000000) := imul_px (-606977273/10000000000) (-105617483/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1550487749/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3181374629/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-606977273/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-105617483/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp96 rp97 h1 h2
  have hx3r : (616870800086620447/40960000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (616870800086620447/40960000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (326887/131072) (329113/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5125/2048) (1113/131072) (by norm_num) hx3
  have hc3r : (-8076676523/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3987540459/5000000000) := cos_encl2 _ (5125/2048) (isub (-8076676523/10000000000) (-3987540459/5000000000) (imul_py (-4013011701/5000000000) (-8025734039/10000000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-50653121/10000000000) (50653121/10000000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1179355257/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6033297563/10000000000) := sin_encl2 _ (5125/2048) (iadd (1179355257/2000000000) (6033297563/10000000000) (imul_nn (5964929393/10000000000) (1193028891/2000000000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-17038277/2500000000) (17038277/2500000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8076676523/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3987540459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1179355257/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6033297563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-450569871/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4373300381/10000000000) := imul_px (-450569871/1000000000) (-4373300381/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3233619099/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (673153641/2000000000) := imul_nn (3233619099/10000000000) (673153641/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-351180803/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-148990719/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1313320913/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (283768079/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (778404283768294917/40960000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (778404283768294917/40960000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (161955/1048576) (184157/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/1024) (11101/1048576) (by norm_num) hx4
  have hc4r : (4923086779/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988151243/1000000000) := cos_encl2 _ (169/1024) (isub (4923086779/5000000000) (988151243/1000000000) (imul_nn (9863566603/10000000000) (1972823877/2000000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-3478609/2000000000) (3478609/2000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (769193853/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747337483/10000000000) := sin_encl2 _ (169/1024) (iadd (769193853/5000000000) (1747337483/10000000000) (imul_nn (20535207/125000000) (1642908629/10000000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-52214427/5000000000) (52214427/5000000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4923086779/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (988151243/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (769193853/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1747337483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (576667913/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4731285809/10000000000) := imul_nn (576667913/1250000000) (4731285809/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (360399427/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (83662831/1000000000) := imul_nn (360399427/5000000000) (83662831/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (802155023/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3539360057/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (83686017/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (36743091/100000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (1807398775662446541/81920000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (1807398775662446541/81920000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1684741/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3303/1024) (6395/524288) (by norm_num) hx5
  have hc5r : (-997497941/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953772067/10000000000) := cos_encl2 _ (3303/1024) (isub (-997497941/1000000000) (-9953772067/10000000000) (imul_py (-79717971/80000000) (-4982002551/5000000000) pt131.1 hd5.1 (by norm_num)) (imul_nx (-2046607/2000000000) (2046607/2000000000) pt131.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-38419621/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143467647/2000000000) := sin_encl2 _ (3303/1024) (iadd (-38419621/400000000) (-143467647/2000000000) (imul_py (-167789117/2000000000) (-33555327/400000000) pt131.2 hd5.1 (by norm_num)) (imul_nx (-6077247/500000000) (6077247/500000000) pt131.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-997497941/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9953772067/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-38419621/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143467647/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1060533357/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4127986809/10000000000) := imul_px (-1060533357/2500000000) (-4127986809/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-16338997/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-297491519/10000000000) := imul_px (-16338997/400000000) (-297491519/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-129189167/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-9197293/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (587793151/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3376817581/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (2012145883942056883/81920000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (2012145883942056883/81920000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5990273/1048576) (6019199/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (733/128) (14463/1048576) (by norm_num) hx6
  have hc6r : (2104190729/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (535207083/625000000) := cos_encl2 _ (733/128) (isub (2104190729/2500000000) (535207083/625000000) (imul_nn (4244817151/5000000000) (4245220971/5000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-36435693/5000000000) (36435693/5000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2700163449/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5165607149/10000000000) := sin_encl2 _ (733/128) (iadd (-2700163449/5000000000) (-5165607149/10000000000) (imul_py (-5283218303/10000000000) (-165084867/312500000) pt132.2 hd6.1 (by norm_num)) (imul_px (-23421719/2000000000) (23421719/2000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2104190729/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (535207083/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2700163449/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5165607149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3159318737/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3305591367/10000000000) := imul_nn (3159318737/10000000000) (3305591367/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1042311153/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1938963901/10000000000) := imul_px (-1042311153/5000000000) (-1938963901/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2125805401/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (543392923/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (854343449/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (17973171/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp108 rp109 h1 h2
  have hx7r : (2185257097388067617/81920000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (2185257097388067617/81920000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (808849/524288) (824431/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1595/1024) (7791/524288) (by norm_num) hx7
  have hc7r : (-16815601/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (56075241/2000000000) := cos_encl2 _ (1595/1024) (isub (-16815601/10000000000) (56075241/2000000000) (imul_nn (65886513/5000000000) (65893789/5000000000) pt133.1 hd7.1 (by norm_num)) (imul_px (-148588627/10000000000) (148588627/10000000000) pt133.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1999213831/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001089949/10000000000) := sin_encl2 _ (1595/1024) (iadd (1999213831/2000000000) (10001089949/10000000000) (imul_nn (9998027539/10000000000) (1999826313/2000000000) pt133.2 hd7.1 (by norm_num)) (imul_px (-122399/625000000) (122399/625000000) pt133.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-16815601/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (56075241/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1999213831/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10001089949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-5980731/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (49860081/5000000000) := imul_px (-5980731/10000000000) (49860081/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (862196189/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3557043303/10000000000) := imul_nn (862196189/2500000000) (3557043303/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (211982467/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2816684777/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (860625641/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4994896983/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (2335212851305405823/81920000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (2335212851305405823/81920000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (884283/262144) (892613/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6941/2048) (4165/262144) (by norm_num) hx8
  have hc8r : (-9734047131/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930991291/2000000000) := cos_encl2 _ (6941/2048) (isub (-9734047131/10000000000) (-1930991291/2000000000) (imul_py (-9695113641/10000000000) (-1938777989/2000000000) pt134.1 hd8.1 (by norm_num)) (imul_nx (-3893349/1000000000) (3893349/1000000000) pt134.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-260450157/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2296116193/10000000000) := sin_encl2 _ (6941/2048) (iadd (-260450157/1000000000) (-2296116193/10000000000) (imul_py (-306307941/1250000000) (-490030847/2000000000) pt134.2 hd8.1 (by norm_num)) (imul_nx (-77019021/5000000000) (77019021/5000000000) pt134.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9734047131/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1930991291/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-260450157/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2296116193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1612490261/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3096511901/10000000000) := imul_px (-1612490261/5000000000) (-3096511901/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-862895641/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-147280853/2000000000) := imul_px (-862895641/10000000000) (-147280853/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-276288963/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-69956781/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (860058141/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2129246359/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp114 rp115 h1 h2
  have hx9r : (616870800086880983/20480000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (616870800086880983/20480000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1307475/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10249/2048) (4397/262144) (by norm_num) hx9
  have hc9r : (1358848863/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3039366431/10000000000) := cos_encl2 _ (10249/2048) (isub (1358848863/5000000000) (3039366431/10000000000) (imul_nn (2878329601/10000000000) (719683639/2500000000) pt135.1 hd9.1 (by norm_num)) (imul_nx (-257011/16000000) (257011/16000000) pt135.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9624970231/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1190881469/1250000000) := sin_encl2 _ (10249/2048) (iadd (-9624970231/10000000000) (-1190881469/1250000000) (imul_py (-9576684571/10000000000) (-2393834353/2500000000) pt135.2 hd9.1 (by norm_num)) (imul_px (-2414283/500000000) (2414283/500000000) pt135.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1358848863/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3039366431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9624970231/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1190881469/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (204309979/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (945892751/10000000000) := imul_nn (204309979/2500000000) (945892751/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1497711739/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2864883353/10000000000) := imul_px (-1497711739/5000000000) (-2864883353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-8997373/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (666065627/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (222404543/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (278721873/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp117 rp118 h1 h2
  have hx10r : (258580305943126253/8192000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16179114155928931857/512000000000000000) := imul_nn (258580305943126253/8192000000000000) (16179114155928931857/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (1221/8192) (1507/8192) hx10r (by norm_num)
  have hd10 := dtrig _ (341/2048) (143/8192) (by norm_num) hx10
  have hc10r : (9831268797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9890633101/10000000000) := cos_encl2 _ (341/2048) (isub (9831268797/10000000000) (9890633101/10000000000) (imul_nn (9860199699/10000000000) (9861702199/10000000000) pt136.1 hd10.1 (by norm_num)) (imul_px (-14465451/5000000000) (14465451/5000000000) pt136.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1484957331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (457375667/2500000000) := sin_encl2 _ (341/2048) (iadd (1484957331/10000000000) (457375667/2500000000) (imul_nn (12946123/78125000) (331471251/2000000000) pt136.2 hd10.1 (by norm_num)) (imul_px (-172146413/10000000000) (172146413/10000000000) pt136.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9831268797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9890633101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1484957331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (457375667/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2790836081/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2910544693/10000000000) := imul_nn (2790836081/10000000000) (2910544693/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (52692493/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (269186473/5000000000) := imul_nn (52692493/1250000000) (269186473/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (500584029/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (44707629/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (86634903/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1931982311/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (1346418195675759191/40960000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33697622268648042939/1024000000000000000) := imul_nn (1346418195675759191/40960000000000000) (33697622268648042939/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (763023/524288) (782193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1509/1024) (9585/524288) (by norm_num) hx11
  have hc11r : (787987847/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288016027/2500000000) := cos_encl2 _ (1509/1024) (isub (787987847/10000000000) (288016027/2500000000) (imul_nn (969944917/10000000000) (485053519/5000000000) pt137.1 hd11.1 (by norm_num)) (imul_px (-18195707/1000000000) (18195707/1000000000) pt137.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4966717341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970568819/10000000000) := sin_encl2 _ (1509/1024) (iadd (4966717341/5000000000) (9970568819/10000000000) (imul_nn (4975585059/5000000000) (9952833383/10000000000) pt137.2 hd11.1 (by norm_num)) (imul_px (-4433859/2500000000) (4433859/2500000000) pt137.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (787987847/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (288016027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4966717341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9970568819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (21232817/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (40285339/1250000000) := imul_nn (21232817/1000000000) (40285339/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2676625047/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1394602061/5000000000) := imul_nn (2676625047/10000000000) (1394602061/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (543049663/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (487361629/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3542974077/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4721186433/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp123 rp124 h1 h2
  have hx12r : (2790550167710871749/81920000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34920393149483313329/1024000000000000000) := imul_nn (2790550167710871749/81920000000000000) (34920393149483313329/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2776585/1048576) (2816503/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2731/1024) (19959/1048576) (by norm_num) hx12
  have hc12r : (-8981737657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-110076981/125000000) := cos_encl2 _ (2731/1024) (isub (-8981737657/10000000000) (-110076981/125000000) (imul_py (-8894753729/10000000000) (-1111642801/1250000000) pt138.1 hd12.1 (by norm_num)) (imul_px (-10872991/1250000000) (10872991/1250000000) pt138.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4399697063/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (947827451/2000000000) := sin_encl2 _ (2731/1024) (iadd (4399697063/10000000000) (947827451/2000000000) (imul_nn (4569003237/10000000000) (4569831081/10000000000) pt138.2 hd12.1 (by norm_num)) (imul_nx (-84653087/5000000000) (84653087/5000000000) pt138.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8981737657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-110076981/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4399697063/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (947827451/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1199542277/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2262606133/10000000000) := imul_px (-1199542277/5000000000) (-2262606133/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (282608517/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2531713/20000000) := imul_nn (282608517/2500000000) (2531713/20000000) hp12 hs12 (by norm_num)
  have hS12 : (316163761/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1636286899/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (934681629/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5987042933/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp126 rp127 h1 h2
  have hx13r : (2880438128428252677/81920000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3604523332041952879/102400000000000000) := imul_nn (2880438128428252677/81920000000000000) (3604523332041952879/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3927617/1048576) (3968447/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7711/2048) (20415/1048576) (by norm_num) hx13
  have hc13r : (-8231825353/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-800291851/1000000000) := cos_encl2 _ (7711/2048) (isub (-8231825353/10000000000) (-800291851/1000000000) (imul_py (-507383827/625000000) (-8116602631/10000000000) pt139.1 hd13.1 (by norm_num)) (imul_nx (-113684121/10000000000) (113684121/10000000000) pt139.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-119944273/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709999819/1250000000) := sin_encl2 _ (7711/2048) (iadd (-119944273/200000000) (-709999819/1250000000) (imul_py (-2919579719/5000000000) (-1459513191/2500000000) pt139.2 hd13.1 (by norm_num)) (imul_nx (-39513553/2500000000) (39513553/2500000000) pt139.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8231825353/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-800291851/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-119944273/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-709999819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2107240183/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-393631957/2000000000) := imul_px (-2107240183/10000000000) (-393631957/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-767604331/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1396883489/10000000000) := imul_px (-767604331/5000000000) (-1396883489/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-895538211/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-165936443/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3138199483/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1147539861/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (150379901/10000000000) (839567073/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (21509997677/5000000000) (62993662761/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-27394122379/10000000000) (-5117215441/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3944063219/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (38247152629/10000000000) := iadd (3944063219/2500000000) (38247152629/10000000000) (iadd (8634075051/2000000000) (31916614917/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4916015031/2000000000) (-4549478161/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-53790931/250000000) (-8887479/62500000) hM hI13 (by norm_num)
  have f3 := icmul (-9978856303/5000000000) (-18159485357/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2499296579/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (3511974337/2000000000) := isub (-2499296579/5000000000) (3511974337/2000000000) (isub (-4631615703/2000000000) (-2397840921/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (445911201/5000000000) (246942209/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-658394999/312500000) (-4787292963/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-10088408783/5000000000) (-2270175377/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-722974763/250000000) (-6745127681/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (63296283/1000000000) (719629061/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-29638619581/10000000000) (-13806736777/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1885944452287/10000000000) (-376327175617/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4283905029/5000000000) (6432952881/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (185168003263/5000000000) (397413793277/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-987592499/5000000000) (-29920581/250000000) hwi hi13 (by norm_num)
  have hZ := iadd (46045102691/1250000000) (396216970037/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1355577681/5000000000) (-5269631/31250000) hwi hr13 (by norm_num)
  have g4 := imul_nx (3285532613/125000000) (289531825921/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-292242981283/10000000000) (-3306611137/125000000) g3 g4 (by norm_num)
  have hPR2 : (27218241701/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (10175082757/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3467395587/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (15341741729/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27218241701/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3467395587/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (35/64) (14053/1024) (4294749/16777216) (27218241701/10000000000) (3467395587/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (28075/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (28075/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp140 rp141 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (389202141884908291/40960000000000000) := imul_nn (2429827441449623577/256000000000000000) (389202141884908291/40960000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3363765/1048576) (3375179/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6581/2048) (5707/1048576) (by norm_num) hx2
  have hc2r : (-9978148431/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246274163/1250000000) := cos_encl2 _ (6581/2048) (isub (-9978148431/10000000000) (-1246274163/1250000000) (imul_py (-9974244733/10000000000) (-4987048501/5000000000) pt92.1 hd2.1 (by norm_num)) (imul_nx (-1951849/5000000000) (1951849/5000000000) pt92.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-192883037/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-662949487/10000000000) := sin_encl2 _ (6581/2048) (iadd (-192883037/2500000000) (-662949487/10000000000) (imul_py (-71724613/1000000000) (-143447101/2000000000) pt92.2 hd2.1 (by norm_num)) (imul_nx (-27143009/5000000000) (27143009/5000000000) pt92.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9978148431/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246274163/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-192883037/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-662949487/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6830056071/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-337554653/500000000) := imul_px (-6830056071/10000000000) (-337554653/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-528114797/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-224450697/5000000000) := imul_px (-528114797/10000000000) (-224450697/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3169943929/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (162445347/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-528114797/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-224450697/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp142 rp143 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1233741600175285877/81920000000000000) := imul_nn (3851185377922792479/256000000000000000) (1233741600175285877/81920000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2615525/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5091/2048) (8933/1048576) (by norm_num) hx3
  have hc3r : (-3988918699/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7873657433/10000000000) := cos_encl2 _ (5091/2048) (isub (-3988918699/5000000000) (-7873657433/10000000000) (imul_py (-990736403/1250000000) (-7925603607/10000000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-25973087/5000000000) (25973087/5000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6029817543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3082541443/5000000000) := sin_encl2 _ (5091/2048) (iadd (6029817543/10000000000) (3082541443/5000000000) (imul_nn (6097339579/10000000000) (121951217/200000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-16880509/2500000000) (16880509/2500000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3988918699/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7873657433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6029817543/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3082541443/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1093703583/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4244198697/10000000000) := imul_px (-1093703583/2500000000) (-4244198697/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1625149683/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (676150481/2000000000) := imul_nn (1625149683/5000000000) (676150481/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1204870403/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-995291757/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2722184569/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2931851011/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp144 rp145 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (77840428376931797/4096000000000000) := imul_nn (4859654882902507269/256000000000000000) (77840428376931797/4096000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (8747/65536) (10133/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (295/2048) (693/65536) (by norm_num) hx4
  have hc4r : (2470176273/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9911616343/10000000000) := cos_encl2 _ (295/2048) (isub (2470176273/2500000000) (9911616343/10000000000) (imul_nn (989588407/1000000000) (1979287473/2000000000) pt98.1 hd4.1 (by norm_num)) (imul_px (-7589489/5000000000) (7589489/5000000000) pt98.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3326813/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1540102059/10000000000) := sin_encl2 _ (295/2048) (iadd (3326813/25000000) (1540102059/10000000000) (imul_nn (717686751/5000000000) (1435453757/10000000000) pt98.2 hd4.1 (by norm_num)) (imul_px (-52324151/5000000000) (52324151/5000000000) pt98.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2470176273/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9911616343/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3326813/25000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1540102059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2265160907/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (580501117/1250000000) := imul_nn (2265160907/5000000000) (580501117/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (610139999/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (140938/1953125) := imul_nn (610139999/10000000000) (140938/1953125) hp4 hs4 (by norm_num)
  have hS4 : (3325451411/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3648717179/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (416540571/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3653453571/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp146 rp147 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (180739877566449377/8192000000000000) := imul_nn (11283769204068933837/512000000000000000) (180739877566449377/8192000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3343827/1048576) (3369517/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1639/512) (12845/1048576) (by norm_num) hx5
  have hc5r : (-4994775469/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7979371/8000000) := cos_encl2 _ (1639/512) (isub (-4994775469/5000000000) (-7979371/8000000) (imul_py (-155972763/156250000) (-623844241/625000000) pt101.1 hd5.1 (by norm_num)) (imul_nx (-3647053/5000000000) (3647053/5000000000) pt101.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-89715239/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236556503/5000000000) := sin_encl2 _ (1639/512) (iadd (-89715239/1250000000) (-236556503/5000000000) (imul_py (-297719899/5000000000) (-7442439/125000000) pt101.2 hd5.1 (by norm_num)) (imul_nx (-61141057/5000000000) (61141057/5000000000) pt101.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4994775469/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-7979371/8000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-89715239/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236556503/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4142827851/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2016869801/5000000000) := imul_px (-4142827851/10000000000) (-2016869801/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-5953017/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-191334847/10000000000) := imul_px (-5953017/200000000) (-191334847/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-20434411/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-385022423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1517336859/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (865529681/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp148 rp149 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (402429176788821047/16384000000000000) := imul_nn (12562025638751345331/512000000000000000) (402429176788821047/16384000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (2995147/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1459/256) (7115/524288) (by norm_num) hx6
  have hc6r : (8267234007/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (84176439/100000000) := cos_encl2 _ (1459/256) (isub (8267234007/10000000000) (84176439/100000000) (imul_nn (2085513709/2500000000) (8342823071/10000000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-74820829/10000000000) (74820829/10000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2813296801/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2699824293/5000000000) := sin_encl2 _ (1459/256) (iadd (-2813296801/5000000000) (-2699824293/5000000000) (imul_py (-5513374939/10000000000) (-5512867249/10000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-113218663/10000000000) (113218663/10000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267234007/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (84176439/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2813296801/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2699824293/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3017518809/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1579825967/5000000000) := imul_nn (3017518809/10000000000) (1579825967/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-528000399/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-246357203/1250000000) := imul_px (-528000399/2500000000) (-246357203/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2200142369/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2774629511/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (461336061/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14912611/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp150 rp151 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (546314274347529273/20480000000000000) := imul_nn (13642776055020251169/512000000000000000) (546314274347529273/20480000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (396597/262144) (404427/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3129/2048) (3915/262144) (by norm_num) hx7
  have hc7r : (140127653/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (115743673/2000000000) := cos_encl2 _ (3129/2048) (isub (140127653/5000000000) (115743673/2000000000) (imul_nn (85892577/2000000000) (214755393/5000000000) pt107.1 hd7.1 (by norm_num)) (imul_px (-149207579/10000000000) (149207579/10000000000) pt107.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4991621523/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997186313/10000000000) := sin_encl2 _ (3129/2048) (iadd (4991621523/5000000000) (9997186313/10000000000) (imul_nn (1248707199/1250000000) (9990771767/10000000000) pt107.2 hd7.1 (by norm_num)) (imul_px (-3207273/5000000000) (3207273/5000000000) pt107.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (140127653/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (115743673/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4991621523/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997186313/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (93796369/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (99833083/5000000000) := imul_nn (93796369/10000000000) (99833083/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (835302609/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3449173171/10000000000) := imul_nn (835302609/2500000000) (3449173171/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1146969369/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2974295677/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2131941279/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4940434271/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (2335212851307456421/81920000000000000) := imul_nn (14578964648710774911/512000000000000000) (2335212851307456421/81920000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3503883/1048576) (3537141/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1719/512) (16629/1048576) (by norm_num) hx8
  have hc8r : (-2450488487/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9732800663/10000000000) := cos_encl2 _ (1719/512) (isub (-2450488487/2500000000) (-9732800663/10000000000) (imul_py (-9767991461/10000000000) (-195335263/200000000) pt110.1 hd8.1 (by norm_num)) (imul_nx (-33962487/10000000000) (33962487/10000000000) pt110.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2296482007/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993199193/5000000000) := sin_encl2 _ (1719/512) (iadd (-2296482007/10000000000) (-993199193/5000000000) (imul_py (-2141574847/10000000000) (-1070652773/5000000000) pt110.2 hd8.1 (by norm_num)) (imul_nx (-3872679/250000000) (3872679/250000000) pt110.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2450488487/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9732800663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2296482007/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-993199193/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3143659467/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-755421841/2500000000) := imul_px (-3143659467/10000000000) (-755421841/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-736522273/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-616705829/10000000000) := imul_px (-736522273/10000000000) (-616705829/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-849720729/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-47391687/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (705472057/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2161864221/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp154 rp155 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (2467483200349575653/81920000000000000) := imul_nn (3851185377924419031/128000000000000000) (2467483200349575653/81920000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2597571/524288) (2615101/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10181/2048) (8765/524288) (by norm_num) hx9
  have hc9r : (1198630617/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2720842011/10000000000) := cos_encl2 _ (10181/2048) (isub (1198630617/5000000000) (2720842011/10000000000) (imul_nn (2558872803/10000000000) (1279615221/5000000000) pt113.1 hd9.1 (by norm_num)) (imul_nx (-161611569/10000000000) (161611569/10000000000) pt113.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1213719571/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9622835689/10000000000) := sin_encl2 _ (10181/2048) (iadd (-1213719571/1250000000) (-9622835689/10000000000) (imul_py (-9666971581/10000000000) (-2416405169/2500000000) pt113.2 hd9.1 (by norm_num)) (imul_px (-42784987/10000000000) (42784987/10000000000) pt113.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1198630617/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2720842011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1213719571/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9622835689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (348276121/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (818186247/10000000000) := imul_nn (348276121/5000000000) (818186247/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1459913741/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-559205453/2000000000) := imul_px (-1459913741/5000000000) (-559205453/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-153168487/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2408733/31250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (607532803/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1527701177/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp156 rp157 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (1292901529716657687/40960000000000000) := imul_nn (1614342408697469421/51200000000000000) (1292901529716657687/40960000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (59871/524288) (78369/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (135/1024) (9249/524288) (by norm_num) hx10
  have hc10r : (9888489737/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (496820609/500000000) := cos_encl2 _ (135/1024) (isub (9888489737/10000000000) (496820609/500000000) (imul_nn (9911679691/10000000000) (4956611113/5000000000) pt116.1 hd10.1 (by norm_num)) (imul_px (-11594977/5000000000) (11594977/5000000000) pt116.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (284864829/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1489423511/10000000000) := sin_encl2 _ (135/1024) (iadd (284864829/2500000000) (1489423511/10000000000) (imul_nn (1314339139/10000000000) (164317961/1250000000) pt116.2 hd10.1 (by norm_num)) (imul_px (-174879823/10000000000) (174879823/10000000000) pt116.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9888489737/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (496820609/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (284864829/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1489423511/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (676970453/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2820686457/10000000000) := imul_nn (676970453/2500000000) (2820686457/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (78007897/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (211404109/5000000000) := imul_nn (78007897/2500000000) (211404109/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (102188533/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3591481017/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (919564391/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (390101879/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp158 rp159 h1 h2
  have hx11r : (8405821878791404887/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (2692836391353572349/81920000000000000) := imul_nn (8405821878791404887/256000000000000000) (2692836391353572349/81920000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (11627/8192) (11925/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (23/16) (149/8192) (by norm_num) hx11
  have hc11r : (1148528309/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (754645373/5000000000) := cos_encl2 _ (23/16) (isub (1148528309/10000000000) (754645373/5000000000) (imul_nn (132879961/1000000000) (265803889/2000000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-180271301/10000000000) (180271301/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4942739819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (39741859/40000000) := sin_encl2 _ (23/16) (iadd (4942739819/5000000000) (39741859/40000000) (imul_nn (4954826239/5000000000) (991129191/1000000000) pt119.2 hd11.1 (by norm_num)) (imul_px (-604321/250000000) (604321/250000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1148528309/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (754645373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4942739819/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (39741859/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (59619469/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (406688121/10000000000) := imul_nn (59619469/2000000000) (406688121/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (641437223/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2677175023/10000000000) := imul_nn (641437223/2500000000) (2677175023/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (285281067/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1999084569/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3485313283/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2313842209/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp160 rp161 h1 h2
  have hx12r : (17421680521657098693/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (2790550167712926839/81920000000000000) := imul_nn (17421680521657098693/512000000000000000) (2790550167712926839/81920000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2737177/1048576) (2777063/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5385/2048) (19943/1048576) (by norm_num) hx12
  have hc12r : (-8809904957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1724381009/2000000000) := cos_encl2 _ (5385/2048) (isub (-8809904957/10000000000) (-1724381009/2000000000) (imul_py (-2179173317/2500000000) (-4357558367/5000000000) pt122.1 hd12.1 (by norm_num)) (imul_px (-93211689/10000000000) (93211689/10000000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (295892147/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266682137/2500000000) := sin_encl2 _ (5385/2048) (iadd (295892147/625000000) (1266682137/2500000000) (imul_nn (612507281/1250000000) (1225236163/2500000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-20722987/1250000000) (20722987/1250000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8809904957/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1724381009/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (295892147/625000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1266682137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2263571359/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2130902323/10000000000) := imul_px (-2263571359/10000000000) (-2130902323/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (585037539/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (325454749/2500000000) := imul_nn (585037539/5000000000) (325454749/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (589239311/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (373453363/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4655388361/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2964751707/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-211526319/2500000000) (-128896099/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (63747905857/10000000000) (81284574389/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6790714077/2500000000) (-6392706969/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (35738944273/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (11091190863/2000000000) := iadd (35738944273/10000000000) (11091190863/2000000000) (iadd (62901800581/10000000000) (81026782191/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8068665643/10000000000) (79991937/31250000) hT hS12 (by norm_num)
  have f2 := imul_py (-537361247/2000000000) (-2036732407/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1755112617/1250000000) (976364247/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-2758214951/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (14243325139/10000000000) := isub (-2758214951/5000000000) (14243325139/10000000000) (isub (202107961/200000000) (1131369043/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (466134883/5000000000) (1025680773/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (8011129269/5000000000) (8922990311/5000000000) hT hi12 (by norm_num)
  have hY := iadd (1059658019/625000000) (3774332279/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31030159133/10000000000) (-29179211301/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-589886733/10000000000) (-255953923/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-30518251287/10000000000) (-3573665571/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1881777479649/10000000000) (-938736743927/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6418762207/5000000000) (8567810059/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (400071261663/10000000000) (85190752139/2000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (751043369/5000000000) (1115373789/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (401573348401/10000000000) (428184508273/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-969692473/2500000000) (-2735551059/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-122486683463/5000000000) (-109839246887/5000000000) hw hi12 (by norm_num)
  have hZI := isub (107899861941/5000000000) (242237815867/10000000000) g3 g4 (by norm_num)
  have hPR2 : (29091817383/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (49952193693/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (411073663/400000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (15592328919/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29091817383/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (411073663/400000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (35/64) (9/16) (28075/2048) (4310651/16777216) (29091817383/10000000000) (411073663/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_G4x_c23
end EM

#print axioms EM.RB2_G4x_c23.tile0
#print axioms EM.RB2_G4x_c23.tile1
#print axioms EM.RB2_G4x_c23.tile2
#print axioms EM.RB2_G4x_c23.tile3
#print axioms EM.RB2_G4x_c23.tile4
#print axioms EM.RB2_G4x_c23.tile5
