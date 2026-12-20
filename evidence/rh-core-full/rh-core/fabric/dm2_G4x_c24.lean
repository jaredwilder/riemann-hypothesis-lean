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
namespace RB2_G4x_c24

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

theorem pt0 : ((-155718197/156250000) ≤ Real.cos (6603/2048) ∧ Real.cos (6603/2048) ≤ (-9965964607/10000000000)) ∧ ((-412173947/5000000000) ≤ Real.sin (6603/2048) ∧ Real.sin (6603/2048) ≤ (-824347893/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4013011701/5000000000) ≤ Real.cos (5125/2048) ∧ Real.cos (5125/2048) ≤ (-8026023401/10000000000)) ∧ ((2982572227/5000000000) ≤ Real.sin (5125/2048) ∧ Real.sin (5125/2048) ≤ (1193028891/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1233014923/1250000000) ≤ Real.cos (169/1024) ∧ Real.cos (169/1024) ≤ (1972823877/2000000000)) ∧ ((410727157/2500000000) ≤ Real.sin (169/1024) ∧ Real.sin (169/1024) ≤ (1642908629/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-79717971/80000000) ≤ Real.cos (3303/1024) ∧ Real.cos (3303/1024) ≤ (-4982373187/5000000000)) ∧ ((-167789117/2000000000) ≤ Real.sin (3303/1024) ∧ Real.sin (3303/1024) ≤ (-52434099/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((8490441941/10000000000) ≤ Real.cos (733/128) ∧ Real.cos (733/128) ≤ (4245220971/5000000000)) ∧ ((-5283218303/10000000000) ≤ Real.sin (733/128) ∧ Real.sin (733/128) ≤ (-2641609151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((131787577/10000000000) ≤ Real.cos (1595/1024) ∧ Real.cos (1595/1024) ≤ (65893789/5000000000)) ∧ ((2499782891/2500000000) ≤ Real.sin (1595/1024) ∧ Real.sin (1595/1024) ≤ (1999826313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9695113641/10000000000) ≤ Real.cos (6941/2048) ∧ Real.cos (6941/2048) ≤ (-242377841/250000000)) ∧ ((-306307941/1250000000) ≤ Real.sin (6941/2048) ∧ Real.sin (6941/2048) ≤ (-2450463527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((575746911/2000000000) ≤ Real.cos (10249/2048) ∧ Real.cos (10249/2048) ≤ (719683639/2500000000)) ∧ ((-9576684571/10000000000) ≤ Real.sin (10249/2048) ∧ Real.sin (10249/2048) ≤ (-957668457/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4930851099/5000000000) ≤ Real.cos (341/2048) ∧ Real.cos (341/2048) ≤ (9861702199/10000000000)) ∧ ((828678127/5000000000) ≤ Real.sin (341/2048) ∧ Real.sin (341/2048) ≤ (331471251/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((970107037/10000000000) ≤ Real.cos (1509/1024) ∧ Real.cos (1509/1024) ≤ (485053519/5000000000)) ∧ ((4976416691/5000000000) ≤ Real.sin (1509/1024) ∧ Real.sin (1509/1024) ≤ (9952833383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8894753729/10000000000) ≤ Real.cos (2731/1024) ∧ Real.cos (2731/1024) ≤ (-138980527/156250000)) ∧ ((114245777/250000000) ≤ Real.sin (2731/1024) ∧ Real.sin (2731/1024) ≤ (4569831081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-507383827/625000000) ≤ Real.cos (7711/2048) ∧ Real.cos (7711/2048) ≤ (-8118141231/10000000000)) ∧ ((-2919579719/5000000000) ≤ Real.sin (7711/2048) ∧ Real.sin (7711/2048) ≤ (-5839159437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-9956988051/10000000000) ≤ Real.cos (207/64) ∧ Real.cos (207/64) ≤ (-199139761/200000000)) ∧ ((-926492833/10000000000) ≤ Real.sin (207/64) ∧ Real.sin (207/64) ≤ (-28952901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-8123943563/10000000000) ≤ Real.cos (5159/2048) ∧ Real.cos (5159/2048) ≤ (-4061971781/5000000000)) ∧ ((5694418/9765625) ≤ Real.sin (5159/2048) ∧ Real.sin (5159/2048) ≤ (5831084033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4913726553/5000000000) ≤ Real.cos (381/2048) ∧ Real.cos (381/2048) ≤ (9827453107/10000000000)) ∧ ((1849639273/10000000000) ≤ Real.sin (381/2048) ∧ Real.sin (381/2048) ≤ (924819637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((8629246653/10000000000) ≤ Real.cos (11783/2048) ∧ Real.cos (11783/2048) ≤ (4314623327/5000000000)) ∧ ((-1010665171/2000000000) ≤ Real.sin (11783/2048) ∧ Real.sin (11783/2048) ≤ (-2526662927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-161170379/10000000000) ≤ Real.cos (1625/1024) ∧ Real.cos (1625/1024) ≤ (-80585189/5000000000)) ∧ ((9998701121/10000000000) ≤ Real.sin (1625/1024) ∧ Real.sin (1625/1024) ≤ (4999350561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((3195065307/10000000000) ≤ Real.cos (10317/2048) ∧ Real.cos (10317/2048) ≤ (798766327/2500000000)) ∧ ((-4737920369/5000000000) ≤ Real.sin (10317/2048) ∧ Real.sin (10317/2048) ≤ (-9475840737/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((9798330893/10000000000) ≤ Real.cos (103/512) ∧ Real.cos (103/512) ≤ (4899165447/5000000000)) ∧ ((249772137/1250000000) ≤ Real.sin (103/512) ∧ Real.sin (103/512) ≤ (1998177097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((605054421/10000000000) ≤ Real.cos (3093/2048) ∧ Real.cos (3093/2048) ≤ (302527211/5000000000)) ∧ ((9981678673/10000000000) ≤ Real.sin (3093/2048) ∧ Real.sin (3093/2048) ≤ (4990839337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-566265137/625000000) ≤ Real.cos (5539/2048) ∧ Real.cos (5539/2048) ≤ (-9060242191/10000000000)) ∧ ((33064519/78125000) ≤ Real.sin (5539/2048) ∧ Real.sin (5539/2048) ≤ (4232258433/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-3943458523/5000000000) ≤ Real.cos (3895/1024) ∧ Real.cos (3895/1024) ≤ (-1577383409/2000000000)) ∧ ((-614788903/1000000000) ≤ Real.sin (3895/1024) ∧ Real.sin (3895/1024) ≤ (-6147889029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((217369929/2000000000) ≤ Real.cos (4937/1024) ∧ Real.cos (4937/1024) ≤ (543424823/5000000000)) ∧ ((-4970381219/5000000000) ≤ Real.sin (4937/1024) ∧ Real.sin (4937/1024) ≤ (-9940762437/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9946461197/10000000000) ≤ Real.cos (3323/1024) ∧ Real.cos (3323/1024) ≤ (-2486615299/2500000000)) ∧ ((-1033397153/10000000000) ≤ Real.sin (3323/1024) ∧ Real.sin (3323/1024) ≤ (-32293661/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-102745309/125000000) ≤ Real.cos (5193/2048) ∧ Real.cos (5193/2048) ≤ (-8219624719/10000000000)) ∧ ((5695416531/10000000000) ≤ Real.sin (5193/2048) ∧ Real.sin (5193/2048) ≤ (1423854133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((4382090277/5000000000) ≤ Real.cos (11839/2048) ∧ Real.cos (11839/2048) ≤ (1752836111/2000000000)) ∧ ((-192620411/400000000) ≤ Real.sin (11839/2048) ∧ Real.sin (11839/2048) ≤ (-2407755137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-113497503/2500000000) ≤ Real.cos (1655/1024) ∧ Real.cos (1655/1024) ≤ (-453990011/10000000000)) ∧ ((9989689337/10000000000) ≤ Real.sin (1655/1024) ∧ Real.sin (1655/1024) ≤ (4994844669/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-4760819381/5000000000) ≤ Real.cos (3535/1024) ∧ Real.cos (3535/1024) ≤ (-9521638761/10000000000)) ∧ ((-305587881/1000000000) ≤ Real.sin (3535/1024) ∧ Real.sin (3535/1024) ≤ (-3055878809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((3512446107/10000000000) ≤ Real.cos (5193/1024) ∧ Real.cos (5193/1024) ≤ (878111527/2500000000)) ∧ ((-4681418651/5000000000) ≤ Real.sin (5193/1024) ∧ Real.sin (5193/1024) ≤ (-9362837301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((9722042391/10000000000) ≤ Real.cos (121/512) ∧ Real.cos (121/512) ≤ (1215255299/1250000000)) ∧ ((2341344003/10000000000) ≤ Real.sin (121/512) ∧ Real.sin (121/512) ≤ (585336001/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((244071841/10000000000) ≤ Real.cos (3167/2048) ∧ Real.cos (3167/2048) ≤ (122035921/5000000000)) ∧ ((9997021003/10000000000) ≤ Real.sin (3167/2048) ∧ Real.sin (3167/2048) ≤ (2499255251/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-1842964487/2000000000) ≤ Real.cos (5617/2048) ∧ Real.cos (5617/2048) ≤ (-4607411217/5000000000)) ∧ ((1942102437/5000000000) ≤ Real.sin (5617/2048) ∧ Real.sin (5617/2048) ≤ (31073639/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((741945527/5000000000) ≤ Real.cos (2489/512) ∧ Real.cos (2489/512) ≤ (296778211/2000000000)) ∧ ((-4944645269/5000000000) ≤ Real.sin (2489/512) ∧ Real.sin (2489/512) ≤ (-9889290537/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((8901478867/10000000000) ≤ Real.cos (11899/2048) ∧ Real.cos (11899/2048) ≤ (2225369717/2500000000)) ∧ ((-284794841/625000000) ≤ Real.sin (11899/2048) ∧ Real.sin (11899/2048) ≤ (-911343491/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-312306803/312500000) ≤ Real.cos (3253/1024) ∧ Real.cos (3253/1024) ≤ (-1998763539/2000000000)) ∧ ((-351579119/10000000000) ≤ Real.sin (3253/1024) ∧ Real.sin (3253/1024) ≤ (-175789559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((7783938117/10000000000) ≤ Real.cos (5739/1024) ∧ Real.cos (5739/1024) ≤ (3891969059/5000000000)) ∧ ((-6277762929/10000000000) ≤ Real.sin (5739/1024) ∧ Real.sin (5739/1024) ≤ (-392360183/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((355271941/2500000000) ≤ Real.cos (9943/2048) ∧ Real.cos (9943/2048) ≤ (284217553/2000000000)) ∧ ((-9898510473/10000000000) ≤ Real.sin (9943/2048) ∧ Real.sin (9943/2048) ≤ (-1237313809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((399980857/400000000) ≤ Real.cos (1611/256) ∧ Real.cos (1611/256) ≤ (4999760713/5000000000)) ∧ ((97832867/10000000000) ≤ Real.sin (1611/256) ∧ Real.sin (1611/256) ≤ (24458217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28075/2048) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28075/2048) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (389202141883886361/40960000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (389202141883886361/40960000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (421897/131072) (423287/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6603/2048) (695/131072) (by norm_num) hx2
  have hc2r : (-1994067131/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9961453459/10000000000) := cos_encl2 _ (6603/2048) (isub (-1994067131/2000000000) (-9961453459/10000000000) (imul_py (-155718197/156250000) (-4982912253/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4371047/10000000000) (4371047/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-219297929/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-385746241/5000000000) := sin_encl2 _ (6603/2048) (iadd (-219297929/2500000000) (-385746241/5000000000) (imul_py (-412173947/5000000000) (-51521019/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-26421911/5000000000) (26421911/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1994067131/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9961453459/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-219297929/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-385746241/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-853088527/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-674517507/1000000000) := imul_px (-853088527/1250000000) (-674517507/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-300219457/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-130599713/2500000000) := imul_px (-300219457/5000000000) (-130599713/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (396911473/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (325482493/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-300219457/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-130599713/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (616870800086620447/40960000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (616870800086620447/40960000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (326887/131072) (329113/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5125/2048) (1113/131072) (by norm_num) hx3
  have hc3r : (-8076676523/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3987540459/5000000000) := cos_encl2 _ (5125/2048) (isub (-8076676523/10000000000) (-3987540459/5000000000) (imul_py (-4013011701/5000000000) (-8025734039/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-50653121/10000000000) (50653121/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1179355257/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6033297563/10000000000) := sin_encl2 _ (5125/2048) (iadd (1179355257/2000000000) (6033297563/10000000000) (imul_nn (5964929393/10000000000) (1193028891/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17038277/2500000000) (17038277/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8076676523/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3987540459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1179355257/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6033297563/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2214507419/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2149434893/5000000000) := imul_px (-2214507419/5000000000) (-2149434893/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3178585103/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3308485161/10000000000) := imul_nn (3178585103/10000000000) (3308485161/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-626861527/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-130505607/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2578146189/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2786086309/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (778404283768294917/40960000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (778404283768294917/40960000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (161955/1048576) (184157/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/1024) (11101/1048576) (by norm_num) hx4
  have hc4r : (4923086779/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (988151243/1000000000) := cos_encl2 _ (169/1024) (isub (4923086779/5000000000) (988151243/1000000000) (imul_nn (9863566603/10000000000) (1972823877/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3478609/2000000000) (3478609/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (769193853/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747337483/10000000000) := sin_encl2 _ (169/1024) (iadd (769193853/5000000000) (1747337483/10000000000) (imul_nn (20535207/125000000) (1642908629/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-52214427/5000000000) (52214427/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4923086779/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (988151243/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (769193853/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1747337483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4514489041/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4629903987/10000000000) := imul_nn (4514489041/10000000000) (4629903987/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (44084603/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (204675267/2500000000) := imul_nn (44084603/625000000) (204675267/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3260765987/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3585859131/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3283499837/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3604787377/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (1807398775662446541/81920000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (1807398775662446541/81920000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1684741/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3303/1024) (6395/524288) (by norm_num) hx5
  have hc5r : (-997497941/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953772067/10000000000) := cos_encl2 _ (3303/1024) (isub (-997497941/1000000000) (-9953772067/10000000000) (imul_py (-79717971/80000000) (-4982002551/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2046607/2000000000) (2046607/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-38419621/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-143467647/2000000000) := sin_encl2 _ (3303/1024) (iadd (-38419621/400000000) (-143467647/2000000000) (imul_py (-167789117/2000000000) (-33555327/400000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-6077247/500000000) (6077247/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-997497941/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9953772067/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-38419621/400000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-143467647/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1034196201/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2012736321/5000000000) := imul_px (-1034196201/2500000000) (-2012736321/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-398330909/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-290103633/10000000000) := imul_px (-398330909/10000000000) (-290103633/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-876018817/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-439613511/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (90161529/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (103583867/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (2012145883942056883/81920000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (2012145883942056883/81920000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5990273/1048576) (6019199/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (733/128) (14463/1048576) (by norm_num) hx6
  have hc6r : (2104190729/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (535207083/625000000) := cos_encl2 _ (733/128) (isub (2104190729/2500000000) (535207083/625000000) (imul_nn (4244817151/5000000000) (4245220971/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-36435693/5000000000) (36435693/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2700163449/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5165607149/10000000000) := sin_encl2 _ (733/128) (iadd (-2700163449/5000000000) (-5165607149/10000000000) (imul_py (-5283218303/10000000000) (-165084867/312500000) pt12.2 hd6.1 (by norm_num)) (imul_px (-23421719/2000000000) (23421719/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2104190729/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (535207083/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2700163449/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5165607149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (307209647/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3214330499/10000000000) := imul_nn (307209647/1000000000) (3214330499/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2027069989/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1885433111/10000000000) := imul_px (-2027069989/10000000000) (-1885433111/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2196077653/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (693679247/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (858098939/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1429250633/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (2185257097388067617/81920000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (2185257097388067617/81920000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (808849/524288) (824431/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1595/1024) (7791/524288) (by norm_num) hx7
  have hc7r : (-16815601/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (56075241/2000000000) := cos_encl2 _ (1595/1024) (isub (-16815601/10000000000) (56075241/2000000000) (imul_nn (65886513/5000000000) (65893789/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-148588627/10000000000) (148588627/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1999213831/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001089949/10000000000) := sin_encl2 _ (1595/1024) (iadd (1999213831/2000000000) (10001089949/10000000000) (imul_nn (9998027539/10000000000) (1999826313/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-122399/625000000) (122399/625000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-16815601/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (56075241/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1999213831/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10001089949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-46413/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (96733827/10000000000) := imul_px (-46413/80000000) (96733827/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1672751551/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1725259991/5000000000) := imul_nn (1672751551/5000000000) (1725259991/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (547569007/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (574290163/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4203602041/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (975954123/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (2335212851305405823/81920000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (2335212851305405823/81920000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (884283/262144) (892613/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6941/2048) (4165/262144) (by norm_num) hx8
  have hc8r : (-9734047131/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1930991291/2000000000) := cos_encl2 _ (6941/2048) (isub (-9734047131/10000000000) (-1930991291/2000000000) (imul_py (-9695113641/10000000000) (-1938777989/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-3893349/1000000000) (3893349/1000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-260450157/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2296116193/10000000000) := sin_encl2 _ (6941/2048) (iadd (-260450157/1000000000) (-2296116193/10000000000) (imul_py (-306307941/1250000000) (-490030847/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-77019021/5000000000) (77019021/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9734047131/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1930991291/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-260450157/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2296116193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1560940277/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-599503903/2000000000) := imul_px (-1560940277/5000000000) (-599503903/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-835309579/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-356431079/5000000000) := imul_px (-835309579/10000000000) (-356431079/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-465802263/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1260687/100000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1684146231/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4166908457/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (616870800086880983/20480000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (616870800086880983/20480000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1307475/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10249/2048) (4397/262144) (by norm_num) hx9
  have hc9r : (1358848863/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3039366431/10000000000) := cos_encl2 _ (10249/2048) (isub (1358848863/5000000000) (3039366431/10000000000) (imul_nn (2878329601/10000000000) (719683639/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-257011/16000000) (257011/16000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9624970231/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1190881469/1250000000) := sin_encl2 _ (10249/2048) (iadd (-9624970231/10000000000) (-1190881469/1250000000) (imul_py (-9576684571/10000000000) (-2393834353/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-2414283/500000000) (2414283/500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1358848863/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3039366431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9624970231/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1190881469/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (394829403/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (913969941/10000000000) := imul_nn (394829403/5000000000) (913969941/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-115773253/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-692049031/2500000000) := imul_px (-115773253/400000000) (-692049031/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-3548643/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (787901241/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (473961137/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1398712333/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (258580305943126253/8192000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16179114155928931857/512000000000000000) := imul_nn (258580305943126253/8192000000000000) (16179114155928931857/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (1221/8192) (1507/8192) hx10r (by norm_num)
  have hd10 := dtrig _ (341/2048) (143/8192) (by norm_num) hx10
  have hc10r : (9831268797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9890633101/10000000000) := cos_encl2 _ (341/2048) (isub (9831268797/10000000000) (9890633101/10000000000) (imul_nn (9860199699/10000000000) (9861702199/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-14465451/5000000000) (14465451/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1484957331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (457375667/2500000000) := sin_encl2 _ (341/2048) (iadd (1484957331/10000000000) (457375667/2500000000) (imul_nn (12946123/78125000) (331471251/2000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-172146413/10000000000) (172146413/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9831268797/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9890633101/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1484957331/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (457375667/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1346106163/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2807690979/10000000000) := imul_nn (1346106163/5000000000) (2807690979/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (81328677/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (519347759/10000000000) := imul_nn (81328677/2000000000) (519347759/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1275133303/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (179779611/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (440302261/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (479515023/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (1346418195675759191/40960000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33697622268648042939/1024000000000000000) := imul_nn (1346418195675759191/40960000000000000) (33697622268648042939/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (763023/524288) (782193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1509/1024) (9585/524288) (by norm_num) hx11
  have hc11r : (787987847/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (288016027/2500000000) := cos_encl2 _ (1509/1024) (isub (787987847/10000000000) (288016027/2500000000) (imul_nn (969944917/10000000000) (485053519/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-18195707/1000000000) (18195707/1000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4966717341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970568819/10000000000) := sin_encl2 _ (1509/1024) (iadd (4966717341/5000000000) (9970568819/10000000000) (imul_nn (4975585059/5000000000) (9952833383/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-4433859/2500000000) (4433859/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (787987847/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (288016027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4966717341/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9970568819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (40904013/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (310431101/10000000000) := imul_nn (40904013/2000000000) (310431101/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2578195491/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2686634041/10000000000) := imul_nn (2578195491/10000000000) (2686634041/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2754786671/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3906023321/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3458800013/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4604694133/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (2790550167710871749/81920000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34920393149483313329/1024000000000000000) := imul_nn (2790550167710871749/81920000000000000) (34920393149483313329/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2776585/1048576) (2816503/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2731/1024) (19959/1048576) (by norm_num) hx12
  have hc12r : (-8981737657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-110076981/125000000) := cos_encl2 _ (2731/1024) (isub (-8981737657/10000000000) (-110076981/125000000) (imul_py (-8894753729/10000000000) (-1111642801/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-10872991/1250000000) (10872991/1250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4399697063/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (947827451/2000000000) := sin_encl2 _ (2731/1024) (iadd (4399697063/10000000000) (947827451/2000000000) (imul_nn (4569003237/10000000000) (4569831081/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-84653087/5000000000) (84653087/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8981737657/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-110076981/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4399697063/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (947827451/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2307721163/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-136027533/625000000) := imul_px (-2307721163/10000000000) (-136027533/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1087384359/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (608824693/5000000000) := imul_nn (1087384359/10000000000) (608824693/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (111766377/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1729582793/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1136546093/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5822343519/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (2880438128428252677/81920000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3604523332041952879/102400000000000000) := imul_nn (2880438128428252677/81920000000000000) (3604523332041952879/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3927617/1048576) (3968447/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7711/2048) (20415/1048576) (by norm_num) hx13
  have hc13r : (-8231825353/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-800291851/1000000000) := cos_encl2 _ (7711/2048) (isub (-8231825353/10000000000) (-800291851/1000000000) (imul_py (-507383827/625000000) (-8116602631/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-113684121/10000000000) (113684121/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-119944273/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-709999819/1250000000) := sin_encl2 _ (7711/2048) (iadd (-119944273/200000000) (-709999819/1250000000) (imul_py (-2919579719/5000000000) (-1459513191/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-39513553/2500000000) (39513553/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8231825353/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-800291851/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-119944273/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-709999819/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1012228679/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1890841053/10000000000) := imul_px (-1012228679/5000000000) (-1890841053/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1474898067/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1342007223/10000000000) := imul_px (-1474898067/10000000000) (-1342007223/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-31547837/200000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-8062913/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (614257261/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (560042037/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (8818811/1250000000) (714755683/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (21051358157/5000000000) (61486490203/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-13158972827/5000000000) (-24580933689/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3963830287/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (37620312197/10000000000) := iadd (3963830287/2500000000) (37620312197/10000000000) (iadd (21086633401/5000000000) (31100622943/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21647546551/10000000000) (-2210608227/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-406030477/2000000000) (-671843879/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19173674871/10000000000) (-17446093899/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-1428882447/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (18993219029/10000000000) := isub (-1428882447/5000000000) (18993219029/10000000000) (isub (-20303858793/10000000000) (-90227921/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (10340537/125000000) (917332241/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-5060239877/2500000000) (-9198450387/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-4853429137/2500000000) (-17479568533/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13891454713/5000000000) (-6480146797/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (3669551/62500000) (668313187/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-28451222613/10000000000) (-6626928837/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1885929803849/10000000000) (-117601326853/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (12851715087/10000000000) (2144317627/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (355784666721/10000000000) (47724805851/1250000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2530119939/10000000000) (-1724709447/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (176627273391/5000000000) (380073737361/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3472863679/10000000000) (-303756881/1250000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (252514928113/10000000000) (13907771111/500000000) hw hi13 (by norm_num)
  have hZI := isub (-281628285899/10000000000) (-254944983161/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6714889409/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (49763540583/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1718156651/2000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (3948070953/1250000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6714889409/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1718156651/2000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (35/64) (9/16) (14053/1024) (2063015/8388608) (6714889409/2500000000) (1718156651/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (28137/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (28137/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9751541109720093129/1024000000000000000) := imul_nn (4870398664197911871/512000000000000000) (9751541109720093129/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3385793/1048576) (3397183/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (207/64) (5695/1048576) (by norm_num) hx2
  have hc2r : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951809251/10000000000) := cos_encl2 _ (207/64) (isub (-2490504999/2500000000) (-9951809251/10000000000) (imul_py (-9956988051/10000000000) (-2489210299/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-1006389/2000000000) (1006389/2000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43620051/500000000) := sin_encl2 _ (207/64) (iadd (-49028549/500000000) (-43620051/500000000) (imul_py (-926492833/10000000000) (-926479167/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-54078147/10000000000) (54078147/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9951809251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-43620051/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6893270439/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-68120239/100000000) := imul_px (-6893270439/10000000000) (-68120239/100000000) hp2 hc2 (by norm_num)
  have hi2 : (-678511081/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-119431883/2000000000) := imul_px (-678511081/10000000000) (-119431883/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3106729561/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (31879761/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-678511081/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-119431883/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30911653966279624863/2048000000000000000) := imul_nn (7719399246319926217/512000000000000000) (30911653966279624863/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2650283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5159/2048) (8875/1048576) (by norm_num) hx3
  have hc3r : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8074299097/10000000000) := cos_encl2 _ (5159/2048) (isub (-102166213/125000000) (-8074299097/10000000000) (imul_py (-8123943563/10000000000) (-4061826287/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-49353477/10000000000) (49353477/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5899843951/10000000000) := sin_encl2 _ (5159/2048) (iadd (5762115253/10000000000) (5899843951/10000000000) (imul_nn (5830875171/10000000000) (5831084033/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-34379959/5000000000) (34379959/5000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8074299097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5899843951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4559599957/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4427708719/10000000000) := imul_px (-4559599957/10000000000) (-4427708719/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (157988747/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3291319047/10000000000) := imul_nn (157988747/500000000) (3291319047/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-363217599/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1239732619/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2481263859/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (168384977/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1950308221942769343/102400000000000000) := imul_nn (9740797328402358387/512000000000000000) (1950308221942769343/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (91979/524288) (103093/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (381/2048) (5557/524288) (by norm_num) hx4
  have hc4r : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923528843/5000000000) := cos_encl2 _ (381/2048) (isub (980729651/1000000000) (4923528843/5000000000) (imul_nn (9826901089/10000000000) (9827453107/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-19604579/10000000000) (19604579/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (195380179/1000000000) := sin_encl2 _ (381/2048) (iadd (1745372861/10000000000) (195380179/1000000000) (imul_nn (1849535377/10000000000) (924819637/5000000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-26040629/2500000000) (26040629/2500000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4923528843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (195380179/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (574390973/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (294674301/625000000) := imul_nn (574390973/1250000000) (294674301/625000000) hp4 hc4 (by norm_num)
  have hi4 : (817780039/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (935483789/10000000000) := imul_nn (817780039/10000000000) (935483789/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (785564347/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3475056197/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1649521949/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3629643421/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4528475454218331363/204800000000000000) := imul_nn (22617430983423295851/1024000000000000000) (4528475454218331363/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3420689/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (13/4) (12817/1048576) (by norm_num) hx5
  have hc5r : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927329151/10000000000) := cos_encl2 _ (13/4) (isub (-2488630429/2500000000) (-9927329151/10000000000) (imul_py (-9941296761/10000000000) (-4970277053/5000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-2644991/2000000000) (2644991/2000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536569/16000000) := sin_encl2 _ (13/4) (iadd (-235052/1953125) (-1536569/16000000) (imul_py (-540975673/5000000000) (-1081870519/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-60757447/5000000000) (60757447/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9927329151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1536569/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4233433233/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4117020513/10000000000) := imul_px (-4233433233/10000000000) (-4117020513/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-15993969/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-99568669/2500000000) := imul_px (-15993969/312500000) (-99568669/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-218235169/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-160491079/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (278723689/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (646273749/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10082947237138965093/409600000000000000) := imul_nn (25179595821048731413/1024000000000000000) (10082947237138965093/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3009317/524288) (3023579/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11783/2048) (7131/524288) (by norm_num) hx6
  have hc6r : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8697978471/10000000000) := cos_encl2 _ (11783/2048) (isub (171194333/200000000) (8697978471/10000000000) (imul_nn (8628448467/10000000000) (4314623327/5000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-68731817/10000000000) (68731817/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616936179/1250000000) := sin_encl2 _ (11783/2048) (iadd (-1034138971/2000000000) (-616936179/1250000000) (imul_py (-1010665171/2000000000) (-78950913/156250000) pt48.2 hd6.1 (by norm_num)) (imul_px (-117369/10000000) (117369/10000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8697978471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-616936179/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (642595579/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3357574509/10000000000) := imul_nn (642595579/2000000000) (3357574509/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-7983921/40000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1852586843/10000000000) := imul_px (-7983921/40000000) (-1852586843/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (42436041/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2715610193/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2472677/31250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (689390951/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13688018465998602987/512000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (13688018465998602987/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1648521/1048576) (1679479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1625/1024) (15479/1048576) (by norm_num) hx7
  have hc7r : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13552743/10000000000) := cos_encl2 _ (1625/1024) (isub (-308770453/10000000000) (-13552743/10000000000) (imul_py (-161170379/10000000000) (-161152817/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-73800037/5000000000) (73800037/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500270077/2500000000) := sin_encl2 _ (1625/1024) (iadd (1249404063/1250000000) (2500270077/2500000000) (imul_nn (999761169/1000000000) (4999350561/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-1189593/5000000000) (1189593/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-13552743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2500270077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-54909509/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4675887/10000000000) := imul_px (-54909509/5000000000) (-4675887/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3448496099/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1778519937/5000000000) := imul_nn (3448496099/10000000000) (1778519937/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (251497879/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1355467153/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4239752739/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (308488861/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58509246658270615599/2048000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (58509246658270615599/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3569969/1048576) (3603151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7005/2048) (16591/1048576) (by norm_num) hx8
  have hc8r : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76552527/80000000) := cos_encl2 _ (7005/2048) (isub (-2414340461/2500000000) (-76552527/80000000) (imul_py (-4806907781/5000000000) (-9612612157/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-21773141/5000000000) (21773141/5000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599731859/10000000000) := sin_encl2 _ (7005/2048) (iadd (-18151899/62500000) (-2599731859/10000000000) (imul_py (-1376095051/5000000000) (-2751845597/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-76056869/5000000000) (76056869/5000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-76552527/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599731859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-799893493/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3068965303/10000000000) := imul_px (-799893493/2500000000) (-3068965303/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-962222927/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6513899/78125000) := imul_px (-962222927/10000000000) (-6513899/78125000) hp8 hs8 (by norm_num)
  have hS8 : (-59379547/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-358030997/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (819382453/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (256377669/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61823307932534292207/2048000000000000000) := imul_nn (7719399246323186513/256000000000000000) (61823307932534292207/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2632329/524288) (2649975/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10317/2048) (8823/524288) (by norm_num) hx9
  have hc9r : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (670905969/2000000000) := cos_encl2 _ (10317/2048) (isub (3035148349/10000000000) (670905969/2000000000) (imul_nn (1597306443/5000000000) (798766327/2500000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-159464537/10000000000) (159464537/10000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2355182671/2500000000) := sin_encl2 _ (10317/2048) (iadd (-9529609013/10000000000) (-2355182671/2500000000) (imul_py (-4737920369/5000000000) (-9474498959/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-2150731/400000000) (2150731/400000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (670905969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2355182671/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (912700613/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (65248497/625000000) := imul_nn (912700613/10000000000) (65248497/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-370718219/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-177056969/625000000) := imul_px (-370718219/1250000000) (-177056969/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-274890327/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (137188991/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15589203/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (793207/6250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32393918380799285253/1024000000000000000) := imul_nn (3235822831183217483/102400000000000000) (32393918380799285253/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (192495/1048576) (229393/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (103/512) (18449/1048576) (by norm_num) hx10
  have hc10r : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9833487497/10000000000) := cos_encl2 _ (103/512) (isub (97616577/100000000) (9833487497/10000000000) (imul_nn (9796814303/10000000000) (4899165447/5000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-35156603/10000000000) (35156603/10000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085286119/5000000000) := sin_encl2 _ (103/512) (iadd (456368169/2500000000) (1085286119/5000000000) (imul_nn (1997867817/10000000000) (1998177097/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-172395141/10000000000) (172395141/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9833487497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1085286119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (138553767/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1446864147/5000000000) := imul_nn (138553767/500000000) (1446864147/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (259101603/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (638740457/10000000000) := imul_nn (259101603/5000000000) (638740457/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2496185013/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3579673249/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (414993633/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1907871657/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67469579290752863031/2048000000000000000) := imul_nn (16848811134311170001/512000000000000000) (67469579290752863031/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (801429/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/2048) (9621/524288) (by norm_num) hx11
  have hc11r : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788224227/10000000000) := cos_encl2 _ (3093/2048) (isub (421782741/10000000000) (788224227/10000000000) (imul_nn (302476273/5000000000) (302527211/5000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-36633961/2000000000) (36633961/2000000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992781787/10000000000) := sin_encl2 _ (3093/2048) (iadd (9968894921/10000000000) (9992781787/10000000000) (imul_nn (4989999017/5000000000) (4990839337/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-11103113/10000000000) (11103113/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788224227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9992781787/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (7103247/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (220500787/10000000000) := imul_nn (7103247/625000000) (220500787/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1343090013/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2795418061/10000000000) := imul_nn (1343090013/5000000000) (2795418061/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (521967393/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (950043509/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (879041823/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2351644859/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (34920393149457596339/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69917818405110082341/2048000000000000000) := imul_nn (34920393149457596339/1024000000000000000) (69917818405110082341/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (351999/131072) (356993/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (5539/2048) (2497/131072) (by norm_num) hx12
  have hc12r : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56112319/62500000) := cos_encl2 _ (5539/2048) (isub (-9140869247/10000000000) (-56112319/62500000) (imul_py (-566265137/625000000) (-1811719619/2000000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-16125411/2000000000) (16125411/2000000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4404861467/10000000000) := sin_encl2 _ (5539/2048) (iadd (4058887401/10000000000) (4404861467/10000000000) (imul_nn (846298087/2000000000) (4232258433/10000000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-86301517/5000000000) (86301517/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56112319/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4404861467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-610397427/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2306750711/10000000000) := imul_px (-610397427/2500000000) (-2306750711/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (10428683/100000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1176569113/10000000000) := imul_nn (10428683/100000000) (1176569113/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (168247257/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (59736933/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (569879449/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5879858831/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (36045233320393797747/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7216998007092039291/204800000000000000) := imul_nn (36045233320393797747/1024000000000000000) (7216998007092039291/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967909/1048576) (4009051/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3895/1024) (20571/1048576) (by norm_num) hx13
  have hc13r : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764789837/10000000000) := cos_encl2 _ (3895/1024) (isub (-1601505309/2000000000) (-7764789837/10000000000) (imul_py (-3943458523/5000000000) (-985674917/1250000000) pt69.1 hd13.1 (by norm_num)) (imul_nx (-120609499/10000000000) (120609499/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2995990079/5000000000) := sin_encl2 _ (3895/1024) (iadd (-157565371/250000000) (-2995990079/5000000000) (imul_py (-614788903/1000000000) (-384169123/625000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-15472581/1000000000) (15472581/1000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7764789837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2995990079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1024911303/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-95479837/500000000) := imul_px (-1024911303/5000000000) (-95479837/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1613387393/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-368402301/2500000000) := imul_px (-1613387393/10000000000) (-368402301/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1881575349/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-83234683/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2945648199/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4406249627/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp73 rp74 h1 h2
  have hx14r : (463583408163375487/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9281894510426208603/256000000000000000) := imul_nn (463583408163375487/12800000000000000) (9281894510426208603/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5034315/1048576) (5076661/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4937/1024) (21173/1048576) (by norm_num) hx14
  have hc14r : (221475687/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (20118359/156250000) := cos_encl2 _ (4937/1024) (isub (221475687/2500000000) (20118359/156250000) (imul_nn (543314039/5000000000) (543424823/5000000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-20072533/1000000000) (20072533/1000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4981354133/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916790071/10000000000) := sin_encl2 _ (4937/1024) (iadd (-4981354133/5000000000) (-9916790071/10000000000) (imul_py (-4970381219/5000000000) (-9938735899/10000000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-5486457/2500000000) (5486457/2500000000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (221475687/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (20118359/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4981354133/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9916790071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (209216993/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (158439061/5000000000) := imul_nn (209216993/10000000000) (158439061/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1225934157/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2341973773/10000000000) := imul_px (-1225934157/5000000000) (-2341973773/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-418089589/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-99295293/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (98755977/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1032137927/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (44993179/10000000000) (39195899/500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (6776453831/10000000000) (886269069/312500000) hT hI14 (by norm_num)
  have e3 := icmul (1464518951/5000000000) (1109073427/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (609405307/625000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (4197602737/1250000000) := iadd (609405307/625000000) (4197602737/1250000000) (iadd (682144701/1000000000) (7286132047/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-22976146027/10000000000) (-1362692141/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-967629307/10000000000) (-22374401/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8581539099/2500000000) (-16393816411/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2007046161/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (16965546781/5000000000) := isub (2007046161/2000000000) (16965546781/5000000000) (isub (-22752402017/10000000000) (-197531417/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-7426831/500000000) (-94801449/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-4210706711/1250000000) (-32140388117/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-8458547577/2500000000) (-16117594783/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (287121719/1000000000) (136047359/312500000) hT hr14 (by norm_num)
  have v2 := imul_nx (212241373/2000000000) (1149313273/10000000000) hM hi14 (by norm_num)
  have hYI := isub (1721903917/10000000000) (3292308623/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-472525339723/2500000000) (-377157640457/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8577270507/10000000000) (3220024109/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-598931769/100000000) (-39453893711/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1579015017/5000000000) (-2008774257/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-31525603467/5000000000) (-647854187/156250000) g1 g2 (by norm_num)
  have g3 := imul_nn (89725537/5000000000) (408142077/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (220823325559/5000000000) (115856990803/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-231624256069/5000000000) (-441238509041/10000000000) g3 g4 (by norm_num)
  have hPR2 : (25492774891/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (10050223091/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5631644873/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (7610930477/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (25492774891/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5631644873/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (35/64) (28137/2048) (2064475/8388608) (25492774891/10000000000) (5631644873/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6886304211/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1701127049/2500000000) := imul_px (-6886304211/10000000000) (-1701127049/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-751637177/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-67117267/1000000000) := imul_px (-751637177/10000000000) (-67117267/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3113695789/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (798872951/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-751637177/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-67117267/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt76.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-922449743/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4480892687/10000000000) := imul_px (-922449743/2000000000) (-4480892687/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3085062829/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (803989949/2500000000) := imul_nn (3085062829/10000000000) (803989949/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-749276463/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1285400883/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (583356413/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1272393563/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4574885213/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4696214963/10000000000) := imul_nn (4574885213/10000000000) (4696214963/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (45720277/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1033921959/10000000000) := imul_nn (45720277/500000000) (1033921959/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3076332287/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (5329397/15625000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (405978899/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (715741817/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-844446039/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4103579213/10000000000) := imul_px (-844446039/2000000000) (-4103579213/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-153736507/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-49871101/1000000000) := imul_px (-153736507/2500000000) (-49871101/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-286474477/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-692765133/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (658221291/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (123199923/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1632280287/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3408689333/10000000000) := imul_nn (1632280287/5000000000) (3408689333/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1905390971/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-88107329/500000000) := imul_px (-1905390971/10000000000) (-88107329/500000000) hp6 hs6 (by norm_num)
  have hS6 : (1059331333/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (13579621/50000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (727494193/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (263570299/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-26809581/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-10519497/1000000000) := imul_px (-26809581/1250000000) (-10519497/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1721931599/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1777698747/5000000000) := imul_nn (1721931599/5000000000) (1777698747/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (952093009/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (261072923/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4171357391/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4873248989/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1585365111/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-121510411/400000000) := imul_px (-1585365111/5000000000) (-121510411/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-106267653/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-186263933/2000000000) := imul_px (-106267653/1000000000) (-186263933/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-316636051/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-85406209/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3108680861/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (985482331/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt82.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt82.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1008577063/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1142282453/10000000000) := imul_nn (1008577063/10000000000) (1142282453/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1466143323/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-559456307/2000000000) := imul_px (-1466143323/5000000000) (-559456307/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-257967141/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (44703213/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (35278843/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1144647789/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1373862043/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1436520153/5000000000) := imul_nn (1373862043/5000000000) (1436520153/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (616045917/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (369633709/5000000000) := imul_nn (616045917/10000000000) (369633709/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (497951389/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1794145857/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (198110033/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1883915207/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt84.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (16765551/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (595691/50000000) := imul_nn (16765551/10000000000) (595691/50000000) hp11 hc11 (by norm_num)
  have hi11 : (134605861/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (279784569/1000000000) := imul_nn (134605861/500000000) (279784569/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (19582207/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1853714957/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (435569669/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4681760897/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt85.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt85.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt85.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt85.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2481104121/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1174084061/5000000000) := imul_px (-2481104121/10000000000) (-1174084061/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (119088753/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (271094697/2500000000) := imul_nn (119088753/1250000000) (271094697/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (203347/80000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (42476931/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (277329211/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1153227937/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (72169980070868874063/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (72169980070868874063/2048000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4009039/1048576) (4049841/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3935/1024) (20401/1048576) (by norm_num) hx13
  have hc13r : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7513849541/10000000000) := cos_encl2 _ (3935/1024) (isub (-3883161879/5000000000) (-7513849541/10000000000) (imul_py (-1910202431/2500000000) (-305574543/400000000) pt86.1 hd13.1 (by norm_num)) (imul_nx (-62757017/5000000000) (62757017/5000000000) pt86.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1575330903/2500000000) := sin_encl2 _ (3935/1024) (iadd (-3299931209/5000000000) (-1575330903/2500000000) (imul_py (-6451203513/10000000000) (-6449982517/10000000000) pt86.2 hd13.1 (by norm_num)) (imul_nx (-29731781/2000000000) (29731781/2000000000) pt86.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7513849541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1575330903/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1988077831/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1847882929/10000000000) := imul_px (-1988077831/10000000000) (-1847882929/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-844739453/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1549686119/10000000000) := imul_px (-844739453/5000000000) (-1549686119/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-15333277/78125000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-488621137/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (274778847/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2108226783/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp73 rp74 h1 h2
  have hx14r : (928189451041976523/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1161515107197308899/32000000000000000) := imul_nn (928189451041976523/25600000000000000) (1161515107197308899/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1269099/262144) (1279637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2489/512) (5269/262144) (by norm_num) hx14
  have hc14r : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (841331117/5000000000) := cos_encl2 _ (2489/512) (isub (321205033/2500000000) (841331117/5000000000) (imul_nn (1483591311/10000000000) (296778211/2000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-198771179/10000000000) (198771179/10000000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928733623/5000000000) := sin_encl2 _ (2489/512) (iadd (-4959558107/5000000000) (-4928733623/5000000000) (imul_py (-4944645269/5000000000) (-4943646461/5000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-7456419/2500000000) (7456419/2500000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (841331117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4928733623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (303426313/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (414110913/10000000000) := imul_nn (303426313/10000000000) (414110913/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2441140109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2327963947/10000000000) := imul_px (-2441140109/10000000000) (-2327963947/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1659233143/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-4656889/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (306648361/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1888489619/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15r : (76196408508386462127/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37246268586265739/1000000000000000) := imul_nn (76196408508386462127/2048000000000000000) (37246268586265739/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3035285/524288) (3057003/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11899/2048) (10859/524288) (by norm_num) hx15
  have hc15r : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8995857139/10000000000) := cos_encl2 _ (11899/2048) (isub (1761038261/2000000000) (8995857139/10000000000) (imul_nn (1112446197/1250000000) (2225369717/2500000000) pt88.1 hd15.1 (by norm_num)) (imul_nx (-94378271/10000000000) (94378271/10000000000) pt88.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092843387/2500000000) := sin_encl2 _ (11899/2048) (iadd (-2370541993/5000000000) (-1092843387/2500000000) (imul_py (-284794841/625000000) (-2277870039/5000000000) pt88.2 hd15.1 (by norm_num)) (imul_px (-18436653/1000000000) (18436653/1000000000) pt88.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1761038261/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8995857139/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2370541993/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1092843387/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (500614761/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2134245393/10000000000) := imul_nn (500614761/2500000000) (2134245393/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-281202683/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-994129053/10000000000) := imul_px (-281202683/2500000000) (-994129053/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (343225901/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2059735169/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-818162371/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (447180283/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-965500861/10000000000) (-38881059/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11252928549/10000000000) (12300951379/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (1501844283/500000000) (6402736179/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (2850953/1600000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (22079554019/5000000000) := iadd (2850953/1600000) (22079554019/5000000000) (iadd (-1221842941/1000000000) (12145427143/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (94310031/200000000) (5665880883/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-104807879/2500000000) (95878403/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-843608049/500000000) (-2982387159/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (19243923733/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (45620796911/10000000000) := isub (19243923733/10000000000) (45620796911/10000000000) (isub (2165993969/5000000000) (28748635931/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-125053441/1250000000) (-453682127/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-15470541357/10000000000) (-13658109943/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-3294193777/2000000000) (-14565474197/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27511323301/10000000000) (587084221/200000000) hT hr15 (by norm_num)
  have v2 := imul_nx (450464727/10000000000) (527255031/10000000000) hM hi15 (by norm_num)
  have hYI := isub (2698406827/1000000000) (28903746323/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1894262847901/10000000000) (-188994510889/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8586730957/10000000000) (1289428711/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-404282175627/10000000000) (-94613441899/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1450363253/10000000000) (-853631871/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-158489273/3906250) (-379307399467/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (859728853/5000000000) (2751957287/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (46971233533/2500000000) (42613743611/2000000000) hw hi15 (by norm_num)
  have hZI := isub (-211349260349/10000000000) (-37026595369/2000000000) g3 g4 (by norm_num)
  have hPR2 : (22847123687/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (50287329151/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3617888013/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (15550123119/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22847123687/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3617888013/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (17/32) (35/64) (3521/256) (1990177/8388608) (22847123687/10000000000) (3617888013/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (28137/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (28137/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9751541109720093129/1024000000000000000) := imul_nn (4870398664197911871/512000000000000000) (9751541109720093129/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3385793/1048576) (3397183/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (207/64) (5695/1048576) (by norm_num) hx2
  have hc2r : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951809251/10000000000) := cos_encl2 _ (207/64) (isub (-2490504999/2500000000) (-9951809251/10000000000) (imul_py (-9956988051/10000000000) (-2489210299/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-1006389/2000000000) (1006389/2000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43620051/500000000) := sin_encl2 _ (207/64) (iadd (-49028549/500000000) (-43620051/500000000) (imul_py (-926492833/10000000000) (-926479167/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-54078147/10000000000) (54078147/10000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9951809251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-43620051/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-852377017/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-673864471/1000000000) := imul_px (-852377017/1250000000) (-673864471/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-8390027/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-73840851/1250000000) := imul_px (-8390027/125000000) (-73840851/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (397622983/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (326135529/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-8390027/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-73840851/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30911653966279624863/2048000000000000000) := imul_nn (7719399246319926217/512000000000000000) (30911653966279624863/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2650283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5159/2048) (8875/1048576) (by norm_num) hx3
  have hc3r : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8074299097/10000000000) := cos_encl2 _ (5159/2048) (isub (-102166213/125000000) (-8074299097/10000000000) (imul_py (-8123943563/10000000000) (-4061826287/5000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-49353477/10000000000) (49353477/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5899843951/10000000000) := sin_encl2 _ (5159/2048) (iadd (5762115253/10000000000) (5899843951/10000000000) (imul_nn (5830875171/10000000000) (5831084033/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-34379959/5000000000) (34379959/5000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8074299097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5899843951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4481998723/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4352352131/10000000000) := imul_px (-4481998723/10000000000) (-4352352131/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1552998861/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (808825769/2500000000) := imul_nn (1552998861/5000000000) (808825769/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1301014859/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1090996841/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1217397781/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (661144067/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1950308221942769343/102400000000000000) := imul_nn (9740797328402358387/512000000000000000) (1950308221942769343/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (91979/524288) (103093/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (381/2048) (5557/524288) (by norm_num) hx4
  have hc4r : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923528843/5000000000) := cos_encl2 _ (381/2048) (isub (980729651/1000000000) (4923528843/5000000000) (imul_nn (9826901089/10000000000) (9827453107/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-19604579/10000000000) (19604579/10000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (195380179/1000000000) := sin_encl2 _ (381/2048) (iadd (1745372861/10000000000) (195380179/1000000000) (imul_nn (1849535377/10000000000) (924819637/5000000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-26040629/2500000000) (26040629/2500000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4923528843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (195380179/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2248331921/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4613760491/10000000000) := imul_nn (2248331921/5000000000) (4613760491/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (80025673/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (228859569/2500000000) := imul_nn (80025673/1000000000) (228859569/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3195648983/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (70455273/200000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (808763073/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (222500909/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4528475454218331363/204800000000000000) := imul_nn (22617430983423295851/1024000000000000000) (4528475454218331363/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3420689/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (13/4) (12817/1048576) (by norm_num) hx5
  have hc5r : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927329151/10000000000) := cos_encl2 _ (13/4) (isub (-2488630429/2500000000) (-9927329151/10000000000) (imul_py (-9941296761/10000000000) (-4970277053/5000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-2644991/2000000000) (2644991/2000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536569/16000000) := sin_encl2 _ (13/4) (iadd (-235052/1953125) (-1536569/16000000) (imul_py (-540975673/5000000000) (-1081870519/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-60757447/5000000000) (60757447/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9927329151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1536569/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1032075167/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4014778683/10000000000) := imul_px (-1032075167/2500000000) (-4014778683/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-62387107/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-97095987/2500000000) := imul_px (-62387107/1250000000) (-97095987/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-186530337/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-492015033/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (683988859/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (792907649/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10082947237138965093/409600000000000000) := imul_nn (25179595821048731413/1024000000000000000) (10082947237138965093/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3009317/524288) (3023579/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11783/2048) (7131/524288) (by norm_num) hx6
  have hc6r : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8697978471/10000000000) := cos_encl2 _ (11783/2048) (isub (171194333/200000000) (8697978471/10000000000) (imul_nn (8628448467/10000000000) (4314623327/5000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-68731817/10000000000) (68731817/10000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616936179/1250000000) := sin_encl2 _ (11783/2048) (iadd (-1034138971/2000000000) (-616936179/1250000000) (imul_py (-1010665171/2000000000) (-78950913/156250000) pt48.2 hd6.1 (by norm_num)) (imul_px (-117369/10000000) (117369/10000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8697978471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-616936179/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (312427421/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3264878489/10000000000) := imul_nn (312427421/1000000000) (3264878489/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-970437583/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-360288149/2000000000) := imul_px (-970437583/5000000000) (-360288149/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (87664901/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (86651983/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (79508027/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1370189851/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13688018465998602987/512000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (13688018465998602987/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1648521/1048576) (1679479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1625/1024) (15479/1048576) (by norm_num) hx7
  have hc7r : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13552743/10000000000) := cos_encl2 _ (1625/1024) (isub (-308770453/10000000000) (-13552743/10000000000) (imul_py (-161170379/10000000000) (-161152817/10000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-73800037/5000000000) (73800037/5000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500270077/2500000000) := sin_encl2 _ (1625/1024) (iadd (1249404063/1250000000) (2500270077/2500000000) (imul_nn (999761169/1000000000) (4999350561/5000000000) pt51.2 hd7.1 (by norm_num)) (imul_nx (-1189593/5000000000) (1189593/5000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-13552743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2500270077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-106530251/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4535857/10000000000) := imul_px (-106530251/10000000000) (-4535857/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3345223091/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (215657291/625000000) := imul_nn (3345223091/10000000000) (215657291/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1042546137/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2768327599/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4140303361/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4820706507/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58509246658270615599/2048000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (58509246658270615599/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3569969/1048576) (3603151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7005/2048) (16591/1048576) (by norm_num) hx8
  have hc8r : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76552527/80000000) := cos_encl2 _ (7005/2048) (isub (-2414340461/2500000000) (-76552527/80000000) (imul_py (-4806907781/5000000000) (-9612612157/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-21773141/5000000000) (21773141/5000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599731859/10000000000) := sin_encl2 _ (7005/2048) (iadd (-18151899/62500000) (-2599731859/10000000000) (imul_py (-1376095051/5000000000) (-2751845597/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-76056869/5000000000) (76056869/5000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-76552527/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599731859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-309728623/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1485426777/5000000000) := imul_px (-309728623/1000000000) (-1485426777/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-931461453/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-80712399/1000000000) := imul_px (-931461453/10000000000) (-80712399/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-253048489/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-40505191/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (802210477/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4013582517/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61823307932534292207/2048000000000000000) := imul_nn (7719399246323186513/256000000000000000) (61823307932534292207/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2632329/524288) (2649975/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10317/2048) (8823/524288) (by norm_num) hx9
  have hc9r : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (670905969/2000000000) := cos_encl2 _ (10317/2048) (isub (3035148349/10000000000) (670905969/2000000000) (imul_nn (1597306443/5000000000) (798766327/2500000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-159464537/10000000000) (159464537/10000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2355182671/2500000000) := sin_encl2 _ (10317/2048) (iadd (-9529609013/10000000000) (-2355182671/2500000000) (imul_py (-4737920369/5000000000) (-9474498959/10000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-2150731/400000000) (2150731/400000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (670905969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2355182671/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (881897791/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (201748589/2000000000) := imul_nn (881897791/10000000000) (201748589/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2865655189/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-10692591/39062500) := imul_px (-2865655189/10000000000) (-10692591/39062500) hp9 hs9 (by norm_num)
  have hS9 : (-26059233/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (80621699/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (343186719/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1276279221/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32393918380799285253/1024000000000000000) := imul_nn (3235822831183217483/102400000000000000) (32393918380799285253/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (192495/1048576) (229393/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (103/512) (18449/1048576) (by norm_num) hx10
  have hc10r : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9833487497/10000000000) := cos_encl2 _ (103/512) (isub (97616577/100000000) (9833487497/10000000000) (imul_nn (9796814303/10000000000) (4899165447/5000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-35156603/10000000000) (35156603/10000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085286119/5000000000) := sin_encl2 _ (103/512) (iadd (456368169/2500000000) (1085286119/5000000000) (imul_nn (1997867817/10000000000) (1998177097/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-172395141/10000000000) (172395141/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9833487497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1085286119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2673149899/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2791468843/10000000000) := imul_nn (2673149899/10000000000) (2791468843/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (3124317/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (616168453/10000000000) := imul_nn (3124317/62500000) (616168453/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1271426867/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3597685833/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (843077439/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (946223837/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67469579290752863031/2048000000000000000) := imul_nn (16848811134311170001/512000000000000000) (67469579290752863031/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (801429/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/2048) (9621/524288) (by norm_num) hx11
  have hc11r : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788224227/10000000000) := cos_encl2 _ (3093/2048) (isub (421782741/10000000000) (788224227/10000000000) (imul_nn (302476273/5000000000) (302527211/5000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-36633961/2000000000) (36633961/2000000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992781787/10000000000) := sin_encl2 _ (3093/2048) (iadd (9968894921/10000000000) (9992781787/10000000000) (imul_nn (4989999017/5000000000) (4990839337/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-11103113/10000000000) (11103113/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788224227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9992781787/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (109472543/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (212392099/10000000000) := imul_nn (109472543/10000000000) (212392099/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1293699549/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (673154867/2500000000) := imul_nn (1293699549/5000000000) (673154867/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2652326277/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (952519483/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3430476537/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2292533571/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (34920393149457596339/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69917818405110082341/2048000000000000000) := imul_nn (34920393149457596339/1024000000000000000) (69917818405110082341/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (351999/131072) (356993/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (5539/2048) (2497/131072) (by norm_num) hx12
  have hc12r : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56112319/62500000) := cos_encl2 _ (5539/2048) (isub (-9140869247/10000000000) (-56112319/62500000) (imul_py (-566265137/625000000) (-1811719619/2000000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-16125411/2000000000) (16125411/2000000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4404861467/10000000000) := sin_encl2 _ (5539/2048) (iadd (4058887401/10000000000) (4404861467/10000000000) (imul_nn (846298087/2000000000) (4232258433/10000000000) pt66.2 hd12.1 (by norm_num)) (imul_nx (-86301517/5000000000) (86301517/5000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9140869247/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56112319/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4058887401/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4404861467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-234860761/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-554725993/2500000000) := imul_px (-234860761/1000000000) (-554725993/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (1003153311/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (141470287/1250000000) := imul_nn (1003153311/10000000000) (141470287/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (303718667/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (39779349/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (554203731/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2858414719/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36045233320393797747/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7216998007092039291/204800000000000000) := imul_nn (36045233320393797747/1024000000000000000) (7216998007092039291/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967909/1048576) (4009051/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3895/1024) (20571/1048576) (by norm_num) hx13
  have hc13r : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7764789837/10000000000) := cos_encl2 _ (3895/1024) (isub (-1601505309/2000000000) (-7764789837/10000000000) (imul_py (-3943458523/5000000000) (-985674917/1250000000) pt69.1 hd13.1 (by norm_num)) (imul_nx (-120609499/10000000000) (120609499/10000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2995990079/5000000000) := sin_encl2 _ (3895/1024) (iadd (-157565371/250000000) (-2995990079/5000000000) (imul_py (-614788903/1000000000) (-384169123/625000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-15472581/1000000000) (15472581/1000000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1601505309/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7764789837/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-157565371/250000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2995990079/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-492323857/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-366915729/2000000000) := imul_px (-492323857/2500000000) (-366915729/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-31000111/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-283143757/2000000000) := imul_px (-31000111/200000000) (-283143757/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1665576761/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-48680937/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1441812149/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4301110653/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (106489549/10000000000) (75471447/1000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (19786900517/5000000000) (5909196799/1000000000) hT hI13 (by norm_num)
  have e3 := icmul (-6400210141/2500000000) (-4769904477/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (14079450019/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (1439886403/400000000) := iadd (14079450019/10000000000) (1439886403/400000000) (iadd (39680290583/10000000000) (2992334123/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2860371907/1250000000) (-3340396521/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-389788153/2000000000) (-126158563/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (-403001443/200000000) (-3680868841/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-3217045421/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (9379308197/5000000000) := isub (-3217045421/10000000000) (9379308197/5000000000) (isub (-10810694813/5000000000) (-347863939/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (802628157/10000000000) (892336991/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-41592127/19531250) (-19428804771/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-20492540867/10000000000) (-926823389/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1082227841/400000000) (-25177083689/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (77422121/1250000000) (140469253/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-2775804229/1000000000) (-25796460657/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-945043355227/5000000000) (-235721694231/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (12865905761/10000000000) (3434692383/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (345959989119/10000000000) (372213911743/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2661896129/10000000000) (-1821450447/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (34329809299/1000000000) (23149528831/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-845490501/2500000000) (-472070319/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (266972504443/10000000000) (292964489119/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-296346451123/10000000000) (-134666428019/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2554831271/1000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (48617741159/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7781528169/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (30911144873/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2554831271/1000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7781528169/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (35/64) (9/16) (28137/2048) (2063015/8388608) (2554831271/1000000000) (7781528169/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1703031237/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3365604983/5000000000) := imul_px (-1703031237/2500000000) (-3365604983/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-371770271/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-663942791/10000000000) := imul_px (-371770271/5000000000) (-663942791/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (796968763/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1634395017/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-371770271/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-663942791/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt76.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt76.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt76.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt76.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1133437859/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-137644717/312500000) := imul_px (-1133437859/2500000000) (-137644717/312500000) hp3 hc3 (by norm_num)
  have hi3 : (75813929/250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (790306597/2500000000) := imul_nn (75813929/250000000) (790306597/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-42058637/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-113584091/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1144508309/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2497283597/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2238427513/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4595584637/10000000000) := imul_nn (2238427513/5000000000) (4595584637/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (223702937/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1011767117/10000000000) := imul_nn (223702937/2500000000) (1011767117/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1565489321/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3459743727/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1591914183/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1754525357/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt78.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt78.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt78.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt78.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-823475169/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4001671183/10000000000) := imul_px (-823475169/2000000000) (-4001671183/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-299837267/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-121581513/2500000000) := imul_px (-299837267/5000000000) (-121581513/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-986397203/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-16935233/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (323019229/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1511362331/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3174432797/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3314582133/10000000000) := imul_nn (3174432797/10000000000) (3314582133/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1852786879/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1713497351/10000000000) := imul_px (-1852786879/10000000000) (-1713497351/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1094017797/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2772654677/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (731366953/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1309227311/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt80.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt80.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt80.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt80.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-208053683/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-102044669/10000000000) := imul_px (-208053683/10000000000) (-102044669/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (835182233/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (172446173/500000000) := imul_nn (835182233/2500000000) (172446173/500000000) hp7 hs7 (by norm_num)
  have hS7 : (1979981911/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (333826251/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (814419177/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4758150771/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt81.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt81.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt81.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt81.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3069364591/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-73516153/250000000) := imul_px (-3069364591/10000000000) (-73516153/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-514351819/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-901546307/10000000000) := imul_px (-514351819/5000000000) (-901546307/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-27234567/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-16877257/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3043392247/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (241037779/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt82.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt82.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt82.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt82.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (974538497/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1103731713/10000000000) := imul_nn (974538497/10000000000) (1103731713/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-283332529/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1351437903/5000000000) := imul_px (-283332529/1000000000) (-1351437903/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-114844183/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (833695601/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (210066957/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (576864329/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2650623841/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2771511933/10000000000) := imul_nn (2650623841/10000000000) (2771511933/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (37142239/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (713142961/10000000000) := imul_nn (37142239/625000000) (713142961/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1267889829/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1802603767/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (804342781/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1866871619/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt84.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt84.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt84.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt84.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (16149019/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (14344627/1250000000) := imul_nn (16149019/10000000000) (14344627/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2593117959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (10527179/39062500) := imul_nn (2593117959/10000000000) (10527179/39062500) hp11 hs11 (by norm_num)
  have hS11 : (2551928677/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (74399291/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (169873037/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4561829443/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt85.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt85.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt85.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt85.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2386617211/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-451748821/2000000000) := imul_px (-2386617211/10000000000) (-451748821/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (229107121/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1043082819/10000000000) := imul_nn (229107121/2500000000) (1043082819/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (82655733/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (292244089/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (539236153/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2802456131/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72169980070868874063/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (72169980070868874063/2048000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4009039/1048576) (4049841/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3935/1024) (20401/1048576) (by norm_num) hx13
  have hc13r : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7513849541/10000000000) := cos_encl2 _ (3935/1024) (isub (-3883161879/5000000000) (-7513849541/10000000000) (imul_py (-1910202431/2500000000) (-305574543/400000000) pt86.1 hd13.1 (by norm_num)) (imul_nx (-62757017/5000000000) (62757017/5000000000) pt86.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1575330903/2500000000) := sin_encl2 _ (3935/1024) (iadd (-3299931209/5000000000) (-1575330903/2500000000) (imul_py (-6451203513/10000000000) (-6449982517/10000000000) pt86.2 hd13.1 (by norm_num)) (imul_nx (-29731781/2000000000) (29731781/2000000000) pt86.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7513849541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1575330903/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1909976293/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55477789/312500000) := imul_px (-1909976293/10000000000) (-55477789/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-1623107811/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-297761407/2000000000) := imul_px (-1623107811/10000000000) (-297761407/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1744664827/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-314068803/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2690781413/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4116105227/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (928189451041976523/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1161515107197308899/32000000000000000) := imul_nn (928189451041976523/25600000000000000) (1161515107197308899/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1269099/262144) (1279637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2489/512) (5269/262144) (by norm_num) hx14
  have hc14r : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (841331117/5000000000) := cos_encl2 _ (2489/512) (isub (321205033/2500000000) (841331117/5000000000) (imul_nn (1483591311/10000000000) (296778211/2000000000) pt87.1 hd14.1 (by norm_num)) (imul_nx (-198771179/10000000000) (198771179/10000000000) pt87.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4928733623/5000000000) := sin_encl2 _ (2489/512) (iadd (-4959558107/5000000000) (-4928733623/5000000000) (imul_py (-4944645269/5000000000) (-4943646461/5000000000) pt87.2 hd14.1 (by norm_num)) (imul_px (-7456419/2500000000) (7456419/2500000000) pt87.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (321205033/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (841331117/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4959558107/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4928733623/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (72792237/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (198691097/5000000000) := imul_nn (72792237/2500000000) (198691097/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1171263039/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2233922323/10000000000) := imul_px (-1171263039/5000000000) (-2233922323/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1453495879/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (83313391/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (69651067/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (235272863/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-37751381/10000000000) (658615321/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (956919957/2000000000) (25887367207/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (509545659/1250000000) (1390837679/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2205803419/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8027333311/2500000000) := iadd (2205803419/2500000000) (8027333311/2500000000) (iadd (1186712101/2500000000) (414780977/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3998249211/2000000000) (114588457/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-852864129/10000000000) (-152361709/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8198841273/2500000000) (-15637456261/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (714751761/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (34794113791/10000000000) := isub (714751761/625000000) (34794113791/10000000000) (isub (-9919442173/5000000000) (1998748699/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-180063807/10000000000) (-63693207/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-6443776813/2000000000) (-15345671973/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-1012467121/312500000) (-770468259/250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4000303071/10000000000) (2732778721/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (122167627/1250000000) (106145713/1000000000) hM hi14 (by norm_num)
  have hYI := isub (2938845941/10000000000) (2244108213/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1894248199463/10000000000) (-1889930460453/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2576019287/2000000000) (17192382813/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-75274050549/10000000000) (-13757226599/2500000000) hw hr14 (by norm_num)
  have g2 := imul_px (-4027360509/10000000000) (-1438656747/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-39650705529/5000000000) (-5790621989/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (93757103/2500000000) (683194681/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (105548946113/2500000000) (88746516109/2000000000) hw hi14 (by norm_num)
  have hZI := isub (-443357552133/10000000000) (-421512589771/10000000000) g3 g4 (by norm_num)
  have hPR2 : (23760546647/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (479641273/100000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3276443457/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (30815687311/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23760546647/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3276443457/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (35/64) (9/16) (3521/256) (1981077/8388608) (23760546647/10000000000) (3276443457/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1692403329/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1338265257/2000000000) := imul_px (-1692403329/2500000000) (-1338265257/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-154855963/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-16461023/1000000000) := imul_px (-154855963/5000000000) (-16461023/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (807596671/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (661734743/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-154855963/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-16461023/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-206597459/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-31554221/80000000) := imul_px (-206597459/500000000) (-31554221/80000000) hp3 hc3 (by norm_num)
  have hi3 : (3403434167/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3599870967/10000000000) := imul_nn (3403434167/10000000000) (3599870967/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-7043457/78125000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-63560391/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3093722241/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3435260737/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2233999179/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (229026001/500000000) := imul_nn (2233999179/5000000000) (229026001/500000000) hp4 hc4 (by norm_num)
  have hi4 : (220281433/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (104765017/2500000000) := imul_nn (220281433/10000000000) (104765017/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1783217931/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (394491611/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1657001837/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (770864161/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt102.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-202269681/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-78776197/200000000) := imul_px (-202269681/500000000) (-78776197/200000000) hp5 hc5 (by norm_num)
  have hi5 : (1528967/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (5052677/250000000) := imul_nn (1528967/5000000000) (5052677/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-239478879/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (305313/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (414632701/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (811285577/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (337594327/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1451870617/5000000000) := imul_nn (337594327/1250000000) (1451870617/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-148063447/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1075886111/5000000000) := imul_px (-148063447/625000000) (-1075886111/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1110898429/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1454923747/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (118505807/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1904655663/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (377018253/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (584877241/10000000000) := imul_nn (377018253/10000000000) (584877241/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (319666823/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1662814391/5000000000) := imul_nn (319666823/1000000000) (1662814391/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2598815111/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (698944947/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2072357343/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1046056889/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3097630273/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1488484037/5000000000) := imul_px (-3097630273/10000000000) (-1488484037/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-426134029/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-223076817/10000000000) := imul_px (-426134029/10000000000) (-223076817/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-249407581/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (517756661/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3718580657/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1251801907/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (76502027/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (508901573/10000000000) := imul_nn (76502027/2500000000) (508901573/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2889911269/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2764198343/10000000000) := imul_px (-2889911269/10000000000) (-2764198343/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-96403527/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (513329117/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (207167347/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (448601857/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2638997647/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2739227659/10000000000) := imul_nn (2638997647/10000000000) (2739227659/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-34536609/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (122638321/10000000000) := imul_px (-34536609/5000000000) (122638321/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2446190593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3765885893/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (75959617/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1182823803/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (277448617/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (759218039/10000000000) := imul_nn (277448617/5000000000) (759218039/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (478161541/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1266199627/5000000000) := imul_nn (478161541/2000000000) (1266199627/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3001087827/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1131275983/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (25203231/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (244902343/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-508264989/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-18466903/100000000) := imul_px (-508264989/2500000000) (-18466903/100000000) hp12 hc12 (by norm_num)
  have hi12 : (676888209/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1557549071/10000000000) := imul_nn (676888209/5000000000) (1557549071/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (968027871/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (41850213/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4504180293/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6455595931/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-292951491/2500000000) (-204193379/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (307023227/50000000) (1378177531/156250000) hT hI12 (by norm_num)
  have e3 := icmul (-1524794967/625000000) (-55400709/25000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (8959029991/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (32817345813/5000000000) := iadd (8959029991/2500000000) (32817345813/5000000000) (iadd (15058209859/2500000000) (43897487613/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (659847123/500000000) (36595395631/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-141216161/500000000) (-1900201061/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2030664627/1250000000) (4672647213/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-3593445331/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (4634880367/2000000000) := isub (-3593445331/10000000000) (4634880367/2000000000) (isub (15097143521/10000000000) (39419718851/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77907247/1000000000) (889463731/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (18455780073/10000000000) (21280926809/10000000000) hT hi12 (by norm_num)
  have hY := iadd (19234852543/10000000000) (1108519527/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5555574579/2000000000) (-5035116521/2000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-681427719/10000000000) (-285562213/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-27206748469/10000000000) (-12247077443/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1869328470231/10000000000) (-465227203369/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1745/1024) (10674285889/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (343652225503/10000000000) (23752855359/625000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2306972509/10000000000) (665028963/2000000000) hwi hi12 (by norm_num)
  have hZ := iadd (86489799503/2500000000) (383370830559/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-27126829/62500000) (-125877913/400000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-291157082221/10000000000) (-251925446773/10000000000) hw hi12 (by norm_num)
  have hZI := isub (247585154133/10000000000) (72002533599/2500000000) g3 g4 (by norm_num)
  have hPR2 : (6788354781/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (5867956279/1000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (518648673/500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (2423615403/625000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6788354781/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (518648673/500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (37/64) (13991/1024) (4146491/16777216) (6788354781/2500000000) (518648673/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

end RB2_G4x_c24
end EM

#print axioms EM.RB2_G4x_c24.tile0
#print axioms EM.RB2_G4x_c24.tile1
#print axioms EM.RB2_G4x_c24.tile2
#print axioms EM.RB2_G4x_c24.tile3
#print axioms EM.RB2_G4x_c24.tile4
#print axioms EM.RB2_G4x_c24.tile5
