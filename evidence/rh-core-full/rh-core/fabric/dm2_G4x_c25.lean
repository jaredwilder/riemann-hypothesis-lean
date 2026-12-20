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
namespace RB2_G4x_c25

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

theorem pt0 : ((-312306803/312500000) ≤ Real.cos (3253/1024) ∧ Real.cos (3253/1024) ≤ (-1998763539/2000000000)) ∧ ((-351579119/10000000000) ≤ Real.sin (3253/1024) ∧ Real.sin (3253/1024) ≤ (-175789559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1888803717/2500000000) ≤ Real.cos (4971/2048) ∧ Real.cos (4971/2048) ≤ (-7555214867/10000000000)) ∧ ((1310247737/2000000000) ≤ Real.sin (4971/2048) ∧ Real.sin (4971/2048) ≤ (3275619343/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1249597377/1250000000) ≤ Real.cos (3191/1024) ∧ Real.cos (3191/1024) ≤ (-1999355803/2000000000)) ∧ ((63447477/2500000000) ≤ Real.sin (3191/1024) ∧ Real.sin (3191/1024) ≤ (253789909/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((7783938117/10000000000) ≤ Real.cos (5739/1024) ∧ Real.cos (5739/1024) ≤ (3891969059/5000000000)) ∧ ((-6277762929/10000000000) ≤ Real.sin (5739/1024) ∧ Real.sin (5739/1024) ≤ (-392360183/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((727367957/5000000000) ≤ Real.cos (1459/1024) ∧ Real.cos (1459/1024) ≤ (290947183/2000000000)) ∧ ((197872427/200000000) ≤ Real.sin (1459/1024) ∧ Real.sin (1459/1024) ≤ (9893621351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((355271941/2500000000) ≤ Real.cos (9943/2048) ∧ Real.cos (9943/2048) ≤ (284217553/2000000000)) ∧ ((-9898510473/10000000000) ≤ Real.sin (9943/2048) ∧ Real.sin (9943/2048) ≤ (-1237313809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((399980857/400000000) ≤ Real.cos (1611/256) ∧ Real.cos (1611/256) ≤ (4999760713/5000000000)) ∧ ((97832867/10000000000) ≤ Real.sin (1611/256) ∧ Real.sin (1611/256) ≤ (24458217/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((643304029/2500000000) ≤ Real.cos (671/512) ∧ Real.cos (671/512) ≤ (2573216117/10000000000)) ∧ ((2415814547/2500000000) ≤ Real.sin (671/512) ∧ Real.sin (671/512) ≤ (9663258189/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4992116857/5000000000) ≤ Real.cos (6549/2048) ∧ Real.cos (6549/2048) ≤ (-9984233713/10000000000)) ∧ ((-112263469/2000000000) ≤ Real.sin (6549/2048) ∧ Real.sin (6549/2048) ≤ (-17541167/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-7771605959/10000000000) ≤ Real.cos (315/128) ∧ Real.cos (315/128) ≤ (-3885802979/5000000000)) ∧ ((1258604637/2000000000) ≤ Real.sin (315/128) ∧ Real.sin (315/128) ≤ (3146511593/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((9937004537/10000000000) ≤ Real.cos (115/1024) ∧ Real.cos (115/1024) ≤ (4968502269/5000000000)) ∧ ((560343827/5000000000) ≤ Real.sin (115/1024) ∧ Real.sin (115/1024) ≤ (224137531/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-4998682369/5000000000) ≤ Real.cos (6481/2048) ∧ Real.cos (6481/2048) ≤ (-9997364737/10000000000)) ∧ ((-22956111/1000000000) ≤ Real.sin (6481/2048) ∧ Real.sin (6481/2048) ≤ (-229561109/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((253518479/312500000) ≤ Real.cos (11589/2048) ∧ Real.cos (11589/2048) ≤ (8112591329/10000000000)) ∧ ((-730858463/1250000000) ≤ Real.sin (11589/2048) ∧ Real.sin (11589/2048) ≤ (-5846867703/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((173600481/2000000000) ≤ Real.cos (3039/2048) ∧ Real.cos (3039/2048) ≤ (434001203/5000000000)) ∧ ((1992451473/2000000000) ≤ Real.sin (3039/2048) ∧ Real.sin (3039/2048) ≤ (4981128683/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((518698881/2500000000) ≤ Real.cos (10079/2048) ∧ Real.cos (10079/2048) ≤ (82991821/400000000)) ∧ ((-9782393549/10000000000) ≤ Real.sin (10079/2048) ∧ Real.sin (10079/2048) ≤ (-2445598387/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9968343999/10000000000) ≤ Real.cos (163/2048) ∧ Real.cos (163/2048) ≤ (1246043/1250000)) ∧ ((198764607/2500000000) ≤ Real.sin (163/2048) ∧ Real.sin (163/2048) ≤ (795058429/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((934393109/5000000000) ≤ Real.cos (177/128) ∧ Real.cos (177/128) ≤ (1868786219/10000000000)) ∧ ((306994691/312500000) ≤ Real.sin (177/128) ∧ Real.sin (177/128) ≤ (9823830113/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-2106974927/2500000000) ≤ Real.cos (2635/1024) ∧ Real.cos (2635/1024) ≤ (-8427899707/10000000000)) ∧ ((5382425709/10000000000) ≤ Real.sin (2635/1024) ∧ Real.sin (2635/1024) ≤ (538242571/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-2161583513/2500000000) ≤ Real.cos (939/256) ∧ Real.cos (939/256) ≤ (-8646334051/10000000000)) ∧ ((-502403299/1000000000) ≤ Real.sin (939/256) ∧ Real.sin (939/256) ≤ (-5024032989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9607347/312500000) ≤ Real.cos (2397/512) ∧ Real.cos (2397/512) ≤ (-307435103/10000000000)) ∧ ((-4997636533/5000000000) ≤ Real.sin (2397/512) ∧ Real.sin (2397/512) ≤ (-1999054613/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-3999865987/5000000000) ≤ Real.cos (1279/512) ∧ Real.cos (1279/512) ≤ (-7999731973/10000000000)) ∧ ((750044669/1250000000) ≤ Real.sin (1279/512) ∧ Real.sin (1279/512) ≤ (6000357353/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-450497357/500000000) ≤ Real.cos (7353/2048) ∧ Real.cos (7353/2048) ≤ (-9009947139/10000000000)) ∧ ((-4338300651/10000000000) ≤ Real.sin (7353/2048) ∧ Real.sin (7353/2048) ≤ (-86766013/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-221199497/2000000000) ≤ Real.cos (589/128) ∧ Real.cos (589/128) ≤ (-276499371/2500000000)) ∧ ((-9938650289/10000000000) ≤ Real.sin (589/128) ∧ Real.sin (589/128) ≤ (-621165643/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6696691267/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6619247391/10000000000) := imul_px (-6696691267/10000000000) (-6619247391/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-7659393/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-162837051/10000000000) := imul_px (-7659393/250000000) (-162837051/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3303308733/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3380752609/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-7659393/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-162837051/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4061625853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1938574479/5000000000) := imul_px (-4061625853/10000000000) (-1938574479/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (836377563/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (707720659/2000000000) := imul_nn (836377563/2500000000) (707720659/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2369741/31250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-496396349/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (759783633/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (843941561/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (437225833/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2241184477/5000000000) := imul_nn (437225833/1000000000) (2241184477/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (43112251/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (205040239/5000000000) := imul_nn (43112251/2000000000) (205040239/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (361394121/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (797194521/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3254695787/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1892923361/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1972465609/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3840993409/10000000000) := imul_px (-1972465609/5000000000) (-3840993409/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2981993/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (98543999/5000000000) := imul_nn (2981993/10000000000) (98543999/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-41373751/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (36244799/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (162883889/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (12446671/31250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2626192631/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2823574553/10000000000) := imul_nn (2626192631/10000000000) (2823574553/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-287951403/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-523091613/2500000000) := imul_px (-287951403/1250000000) (-523091613/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2295202623/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2968553749/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (238516639/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (472642067/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (365727589/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (283680881/5000000000) := imul_nn (365727589/10000000000) (283680881/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (620187353/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3226035261/10000000000) := imul_nn (620187353/2000000000) (3226035261/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (665232553/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3535915511/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4055003321/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5116603529/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-749650377/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-720449249/2500000000) := imul_px (-749650377/2500000000) (-720449249/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-82502173/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-43189049/2000000000) := imul_px (-82502173/2000000000) (-43189049/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2638057/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (130823703/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (455311557/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1225164571/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (147840313/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (491726689/10000000000) := imul_nn (147840313/5000000000) (491726689/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2792379851/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-667727321/2500000000) := imul_px (-2792379851/10000000000) (-667727321/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-4199067/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (286461301/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (170022521/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2229749/10000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (159108729/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2642428031/10000000000) := imul_nn (159108729/625000000) (2642428031/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-66632289/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (118304493/10000000000) := imul_px (-66632289/10000000000) (118304493/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1251874497/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (757654647/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (195870079/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2348053493/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (534491569/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (29251941/400000000) := imul_nn (534491569/10000000000) (29251941/400000000) hp11 hc11 (by norm_num)
  have hi11 : (460577737/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1219636353/5000000000) := imul_nn (460577737/2000000000) (1219636353/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (3038240563/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (56494647/125000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3086369001/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4787326199/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1906694337/10000000000) (-308571307/2500000000) hM hS11 (by norm_num)
  have e2 := imul_nn (5259486237/1250000000) (16352412317/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (5879407259/10000000000) (321771351/400000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (23024301409/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (14443929563/2000000000) := iadd (23024301409/5000000000) (14443929563/2000000000) (iadd (40169195559/10000000000) (1604384101/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1656790557/400000000) (30875648679/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-2019653241/10000000000) (-626918703/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (5066355107/2000000000) (13415999883/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3168320313/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (4804896883/1250000000) := isub (3168320313/2000000000) (4804896883/1250000000) (isub (42673601331/10000000000) (63770950599/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-154258283/5000000000) (-217137199/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (627896993/200000000) (1041499769/312500000) hT hi11 (by norm_num)
  have hY := iadd (7771583271/2500000000) (33110855409/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7286623343/10000000000) (4995897297/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-1029068173/10000000000) (-58471783/625000000) hM hi11 (by norm_num)
  have hYI := isub (8222171871/10000000000) (11020862767/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1869304056169/10000000000) (-1860884399413/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21301269531/10000000000) (25618286133/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-68350964953/5000000000) (-24865675559/2500000000) hw hr11 (by norm_num)
  have g2 := imul_nn (4905445257/10000000000) (3124499307/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-131796484649/10000000000) (-46606851811/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1138534897/10000000000) (1873461487/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-455974236343/10000000000) (-1714163851/40000000) hw hi11 (by norm_num)
  have hZI := isub (429679497647/10000000000) (45784769783/1000000000) g3 g4 (by norm_num)
  have hPR2 : (5698943379/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (13992579213/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1358631789/1000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (7559326459/2000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5698943379/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1358631789/1000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (37/64) (19/32) (13991/1024) (4194353/16777216) (5698943379/2000000000) (1358631789/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1352924609/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6683424623/10000000000) := imul_px (-1352924609/2000000000) (-6683424623/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-112896363/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-152618309/5000000000) := imul_px (-112896363/2500000000) (-152618309/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (647075391/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3316575377/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-112896363/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-152618309/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2123219289/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2030516161/5000000000) := imul_px (-2123219289/5000000000) (-2030516161/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1632237493/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3462876743/10000000000) := imul_nn (1632237493/5000000000) (3462876743/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1011061623/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-148891389/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1406444767/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (25261121/80000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2223431153/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (114175411/250000000) := imul_nn (2223431153/5000000000) (114175411/250000000) hp4 hc4 (by norm_num)
  have hi4 : (408324897/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (610293979/10000000000) := imul_nn (408324897/10000000000) (610293979/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3435800683/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (764511899/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3221214431/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (470991763/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-505672581/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3939293557/10000000000) := imul_px (-505672581/1250000000) (-3939293557/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-191932643/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (6283653/10000000000) := imul_px (-191932643/10000000000) (6283653/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-121915993/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-58367031/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (757320447/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3774217757/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2821628839/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3019309051/10000000000) := imul_nn (2821628839/10000000000) (3019309051/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2214890693/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-997916959/5000000000) := imul_px (-2214890693/10000000000) (-997916959/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1106024437/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2902574989/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (162878219/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1778383839/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (37258179/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (77768259/2000000000) := imul_nn (37258179/2000000000) (77768259/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1612309469/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1671378919/5000000000) := imul_nn (1612309469/5000000000) (1671378919/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2398339769/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (822854071/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4039010033/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5121141677/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-615398043/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2945086601/10000000000) := imul_px (-615398043/2000000000) (-2945086601/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-309538093/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-82236773/2000000000) := imul_px (-309538093/5000000000) (-82236773/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-339325223/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (346329683/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3419933847/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1177489453/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (24541597/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (348701871/5000000000) := imul_nn (24541597/500000000) (348701871/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2862444527/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2725565427/10000000000) := imul_px (-2862444527/10000000000) (-2725565427/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-93909253/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (41749337/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13937233/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (396878477/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp55 rp56 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (3221546803606660201/102400000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (120263/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (163/2048) (36807/1048576) (by norm_num) hx10
  have hc10r : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998126027/5000000000) := cos_encl2 _ (163/2048) (isub (9934294733/10000000000) (4998126027/5000000000) (imul_nn (9962202787/10000000000) (1246043/1250000) pt54.1 hd10.1 (by norm_num)) (imul_px (-13954027/5000000000) (13954027/5000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (22899323/200000000) := sin_encl2 _ (163/2048) (iadd (222330447/5000000000) (22899323/200000000) (imul_nn (158913723/2000000000) (795058429/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-349907721/10000000000) (349907721/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4998126027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (22899323/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (52485797/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1368697309/5000000000) := imul_nn (52485797/200000000) (1368697309/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (23492741/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (313539931/10000000000) := imul_nn (23492741/2000000000) (313539931/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (152279459/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3781128043/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (26998121/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (574483079/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp58 rp59 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (16774476380854449547/512000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1411701/1048576) (1488267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (177/128) (38283/1048576) (by norm_num) hx11
  have hc11r : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2227449481/10000000000) := cos_encl2 _ (177/128) (isub (1508877461/10000000000) (2227449481/10000000000) (imul_nn (1867540723/10000000000) (1868786219/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-179331631/5000000000) (179331631/5000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (989205859/1000000000) := sin_encl2 _ (177/128) (iadd (2437263581/2500000000) (989205859/1000000000) (imul_nn (9817282801/10000000000) (9823830113/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-68228477/10000000000) (68228477/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2227449481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (989205859/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (188611661/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (115625803/2000000000) := imul_nn (188611661/5000000000) (115625803/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (609322287/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (256745939/1000000000) := imul_nn (609322287/2500000000) (256745939/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1406847333/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2179628529/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3112242173/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2432695853/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp61 rp62 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329365/524288) (1368875/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2635/1024) (19755/524288) (by norm_num) hx12
  have hc12r : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4109554441/5000000000) := cos_encl2 _ (2635/1024) (isub (-1726141549/2000000000) (-4109554441/5000000000) (imul_py (-2106974927/2500000000) (-8421916919/10000000000) pt60.1 hd12.1 (by norm_num)) (imul_px (-202808037/10000000000) (202808037/10000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5699986209/10000000000) := sin_encl2 _ (2635/1024) (iadd (5061044339/10000000000) (5699986209/10000000000) (imul_nn (2689302419/5000000000) (538242571/1000000000) pt60.2 hd12.1 (by norm_num)) (imul_nx (-317560499/10000000000) (317560499/10000000000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4109554441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5699986209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1066540241/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-976996083/5000000000) := imul_px (-1066540241/5000000000) (-976996083/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1203201117/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (704376147/5000000000) := imul_nn (1203201117/10000000000) (704376147/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (85076773/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (601316223/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (431544329/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (196067/312500) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp64 rp65 h1 h2
  have hx13r : (35886206460231240609/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1798285994516909673/51200000000000000) := imul_nn (35886206460231240609/1024000000000000000) (1798285994516909673/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1902685/524288) (1943459/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (939/256) (20387/524288) (by norm_num) hx13
  have hc13r : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8444437087/10000000000) := cos_encl2 _ (939/256) (isub (-8841694161/10000000000) (-8444437087/10000000000) (imul_py (-2161583513/2500000000) (-2159949299/2500000000) pt63.1 hd13.1 (by norm_num)) (imul_nx (-195360109/10000000000) (195360109/10000000000) pt63.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234201049/500000000) := sin_encl2 _ (939/256) (iadd (-2680123349/5000000000) (-234201049/500000000) (imul_py (-502403299/1000000000) (-78441167/156250000) pt63.2 hd13.1 (by norm_num)) (imul_nx (-84053427/2500000000) (84053427/2500000000) pt63.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8444437087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-234201049/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2089020321/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1916778483/10000000000) := imul_px (-2089020321/10000000000) (-1916778483/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1266461391/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-33225389/312500000) := imul_px (-1266461391/10000000000) (-33225389/312500000) hp13 hs13 (by norm_num)
  have hS13 : (-1408406137/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (488486409/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3048981899/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (162841611/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp67 rp68 h1 h2
  have hx14r : (461538138732924389/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2312803867242355209/64000000000000000) := imul_nn (461538138732924389/12800000000000000) (2312803867242355209/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4867113/1048576) (4950999/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2397/512) (41943/1048576) (by norm_num) hx14
  have hc14r : (-353622823/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (92621387/10000000000) := cos_encl2 _ (2397/512) (isub (-353622823/5000000000) (92621387/10000000000) (imul_py (-9607347/312500000) (-61437831/2000000000) pt66.1 hd14.1 (by norm_num)) (imul_nx (-199905271/5000000000) (199905271/5000000000) pt66.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-10007570459/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2493744867/2500000000) := sin_encl2 _ (2397/512) (iadd (-10007570459/10000000000) (-2493744867/2500000000) (imul_py (-4997636533/5000000000) (-9987276861/10000000000) pt66.2 hd14.1 (by norm_num)) (imul_nx (-12297393/10000000000) (12297393/10000000000) pt66.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-353622823/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (92621387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-10007570459/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2493744867/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-160277877/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (2623763/1250000000) := imul_px (-160277877/10000000000) (2623763/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2267942049/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-216923431/1000000000) := imul_px (-2267942049/10000000000) (-216923431/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-784342007/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (509476513/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (15620797/200000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1520848621/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-8915839/400000000) (686299257/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (10671414591/10000000000) (8330210689/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1121945139/5000000000) (18366341/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4102314169/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (21315607079/5000000000) := iadd (4102314169/5000000000) (21315607079/5000000000) (iadd (1306064827/1250000000) (21168676351/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-429611079/200000000) (3488222493/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-83171409/625000000) (-164750593/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-15875594343/5000000000) (-1518464017/500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1152278447/1250000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (5007297027/1250000000) := isub (1152278447/1250000000) (5007297027/1250000000) (isub (-5287763191/2500000000) (830718753/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-9183171/10000000000) (17530393/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-31055745519/10000000000) (-7409608699/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-3106492869/1000000000) (-3696039153/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-219474257/1000000000) (143712519/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (228786431/2500000000) (992224647/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-3186967217/10000000000) (-313860343/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-375522041321/2000000000) (-186917222023/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17078857421/10000000000) (2674484253/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (-3941123351/10000000000) (1203757511/400000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2426230119/5000000000) (-3704804349/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-8793583589/10000000000) (13194566713/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-342928527/10000000000) (44910163/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (202733625571/5000000000) (1330722231/31250000) hw hi14 (by norm_num)
  have hZI := isub (-426174042447/10000000000) (-405422340979/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2293644219/1000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (58320756679/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3497668833/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (7847726321/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2293644219/1000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3497668833/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (37/64) (7011/512) (3802097/16777216) (2293644219/1000000000) (3497668833/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-26767019/40000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1322286169/2000000000) := imul_px (-26767019/40000000) (-1322286169/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-111680247/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-75487153/2500000000) := imul_px (-111680247/2500000000) (-75487153/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (13232981/40000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (677713831/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-111680247/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-75487153/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4174166709/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3991916577/10000000000) := imul_px (-4174166709/10000000000) (-3991916577/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3208916053/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (425492579/1250000000) := imul_nn (3208916053/10000000000) (425492579/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-865921459/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-301673711/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (552439013/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (155099601/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (217578759/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (558644341/1250000000) := imul_nn (217578759/500000000) (558644341/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (399575333/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (298608321/5000000000) := imul_nn (399575333/10000000000) (298608321/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3485653721/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1932903653/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1580885199/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1849604331/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3944918569/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-240091569/625000000) := imul_px (-3944918569/10000000000) (-240091569/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-187166231/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3063803/5000000000) := imul_px (-187166231/10000000000) (3063803/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-28704053/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (12171101/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2974604167/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (926334067/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2743729779/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (587190353/2000000000) := imul_nn (2743729779/10000000000) (587190353/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2153741843/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1940733267/10000000000) := imul_px (-2153741843/10000000000) (-1940733267/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2284464931/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2960293967/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (205215581/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1764603001/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (180711993/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (188598279/5000000000) := imul_nn (180711993/10000000000) (188598279/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (125122017/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (810662837/2500000000) := imul_nn (125122017/400000000) (810662837/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (616294231/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (133499621/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3948912749/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5007254349/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-186163831/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1425467373/5000000000) := imul_px (-186163831/625000000) (-1425467373/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-119856963/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-15921547/400000000) := imul_px (-119856963/2000000000) (-15921547/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-128361093/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (486555779/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1674813967/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2304607837/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (47426683/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (673867111/10000000000) := imul_nn (47426683/1000000000) (673867111/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2765840083/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-82299381/312500000) := imul_px (-2765840083/10000000000) (-82299381/312500000) hp9 hs9 (by norm_num)
  have hS9 : (-19588771/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (116042289/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (583787851/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (987817741/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (3221546803606660201/102400000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (120263/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (163/2048) (36807/1048576) (by norm_num) hx10
  have hc10r : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998126027/5000000000) := cos_encl2 _ (163/2048) (isub (9934294733/10000000000) (4998126027/5000000000) (imul_nn (9962202787/10000000000) (1246043/1250000) pt54.1 hd10.1 (by norm_num)) (imul_px (-13954027/5000000000) (13954027/5000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (22899323/200000000) := sin_encl2 _ (163/2048) (iadd (222330447/5000000000) (22899323/200000000) (imul_nn (158913723/2000000000) (795058429/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-349907721/10000000000) (349907721/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4998126027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (22899323/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2531551617/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2640659767/10000000000) := imul_nn (2531551617/10000000000) (2640659767/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (28328181/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (60491993/2000000000) := imul_nn (28328181/2500000000) (60491993/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (99694963/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3801082657/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27884023/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2278095447/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (16774476380854449547/512000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1411701/1048576) (1488267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (177/128) (38283/1048576) (by norm_num) hx11
  have hc11r : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2227449481/10000000000) := cos_encl2 _ (177/128) (isub (1508877461/10000000000) (2227449481/10000000000) (imul_nn (1867540723/10000000000) (1868786219/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-179331631/5000000000) (179331631/5000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (989205859/1000000000) := sin_encl2 _ (177/128) (iadd (2437263581/2500000000) (989205859/1000000000) (imul_nn (9817282801/10000000000) (9823830113/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-68228477/10000000000) (68228477/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2227449481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (989205859/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (363351397/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (139217219/2500000000) := imul_nn (363351397/10000000000) (139217219/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2347660831/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2473043539/10000000000) := imul_nn (2347660831/10000000000) (2473043539/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (89241421/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4357951533/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1522380703/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2375569493/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp69 rp70 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329365/524288) (1368875/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2635/1024) (19755/524288) (by norm_num) hx12
  have hc12r : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4109554441/5000000000) := cos_encl2 _ (2635/1024) (isub (-1726141549/2000000000) (-4109554441/5000000000) (imul_py (-2106974927/2500000000) (-8421916919/10000000000) pt60.1 hd12.1 (by norm_num)) (imul_px (-202808037/10000000000) (202808037/10000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5699986209/10000000000) := sin_encl2 _ (2635/1024) (iadd (5061044339/10000000000) (5699986209/10000000000) (imul_nn (2689302419/5000000000) (538242571/1000000000) pt60.2 hd12.1 (by norm_num)) (imul_nx (-317560499/10000000000) (317560499/10000000000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4109554441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5699986209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2051847313/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-469894813/2500000000) := imul_px (-2051847313/10000000000) (-469894813/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (578690103/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1355103397/10000000000) := imul_nn (578690103/5000000000) (1355103397/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (803878159/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2478372281/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1050535403/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6106242383/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp71 rp72 h1 h2
  have hx13r : (35886206460231240609/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1798285994516909673/51200000000000000) := imul_nn (35886206460231240609/1024000000000000000) (1798285994516909673/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1902685/524288) (1943459/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (939/256) (20387/524288) (by norm_num) hx13
  have hc13r : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8444437087/10000000000) := cos_encl2 _ (939/256) (isub (-8841694161/10000000000) (-8444437087/10000000000) (imul_py (-2161583513/2500000000) (-2159949299/2500000000) pt63.1 hd13.1 (by norm_num)) (imul_nx (-195360109/10000000000) (195360109/10000000000) pt63.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234201049/500000000) := sin_encl2 _ (939/256) (iadd (-2680123349/5000000000) (-234201049/500000000) (imul_py (-502403299/1000000000) (-78441167/156250000) pt63.2 hd13.1 (by norm_num)) (imul_nx (-84053427/2500000000) (84053427/2500000000) pt63.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8841694161/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8444437087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2680123349/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-234201049/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-25086917/125000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1841478147/10000000000) := imul_px (-25086917/125000000) (-1841478147/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1216708577/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1021444317/10000000000) := imul_px (-1216708577/10000000000) (-1021444317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1203075201/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (318447067/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (597086607/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2542399033/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-268689713/10000000000) (507547351/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (40790228117/10000000000) (17406991817/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-326129921/125000000) (-23939215911/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3607786181/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (11549074677/2500000000) := iadd (3607786181/2500000000) (11549074677/2500000000) (iadd (10130384601/2500000000) (70135514619/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16474141083/10000000000) (8721220261/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-429029837/2000000000) (-121283217/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (-15817211501/10000000000) (-13278776121/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-247816599/1250000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (26683580947/10000000000) := isub (-247816599/1250000000) (26683580947/10000000000) (isub (-15261308913/10000000000) (5433184723/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (748100497/10000000000) (846683449/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-83304139/50000000) (-13956081483/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-15912727303/10000000000) (-6554699017/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3435241701/1250000000) (-12580137087/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (414961753/10000000000) (513298931/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-27995232539/10000000000) (-25575235927/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1877585792543/10000000000) (-1869147806167/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21348571777/10000000000) (25675048829/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (21512467741/625000000) (23551419469/625000000) hw hr13 (by norm_num)
  have g2 := imul_px (-3123905213/10000000000) (-2180637731/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (341075578643/10000000000) (374642073773/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-644107819/1250000000) (-3931292839/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (23865380053/1250000000) (45689494757/2000000000) hw hi13 (by norm_num)
  have hZI := isub (-233600336337/10000000000) (-194854333263/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4634445131/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (11310842823/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9307647117/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (39432130979/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4634445131/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9307647117/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (37/64) (19/32) (7011/512) (3808217/16777216) (4634445131/2000000000) (9307647117/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1745/128) ≤ t) (h4 : t ≤ (13991/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1745/128) ≤ t ∧ t ≤ (13991/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp73 rp74 h1 h2
  have hx2r : (120954183007547943/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4848911101613314247/512000000000000000) := imul_nn (120954183007547943/12800000000000000) (4848911101613314247/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1659985/524288) (1671087/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3253/1024) (5551/524288) (by norm_num) hx2
  have hc2r : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989535133/10000000000) := cos_encl2 _ (3253/1024) (isub (-2499385027/2500000000) (-9989535133/10000000000) (imul_py (-312306803/312500000) (-1998651509/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-930603/2500000000) (930603/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49149589/2000000000) := sin_encl2 _ (3253/1024) (iadd (-228695293/5000000000) (-49149589/2000000000) (imul_py (-351579119/10000000000) (-87889853/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-105811467/10000000000) (105811467/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2499385027/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9989535133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-228695293/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-49149589/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6624554613/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5060477/7812500) := imul_px (-6624554613/10000000000) (-5060477/7812500) hp2 hc2 (by norm_num)
  have hi2 : (-60615089/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-39836947/2500000000) := imul_px (-60615089/2000000000) (-39836947/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3375445387/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2752023/7812500) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-60615089/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-39836947/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (191707844372422561/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15370684530767965009/1024000000000000000) := imul_nn (191707844372422561/12800000000000000) (15370684530767965009/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1263757/524288) (1281395/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (4971/2048) (8819/524288) (by norm_num) hx3
  have hc3r : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3721974119/5000000000) := cos_encl2 _ (4971/2048) (isub (-7665412649/10000000000) (-3721974119/5000000000) (imul_py (-1888803717/2500000000) (-7554146019/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-110197781/10000000000) (110197781/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3339162129/5000000000) := sin_encl2 _ (4971/2048) (iadd (6423226299/10000000000) (3339162129/5000000000) (imul_nn (6550311871/10000000000) (3275619343/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-31771393/2500000000) (31771393/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7665412649/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3721974119/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6423226299/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3339162129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-798500009/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3746298749/10000000000) := imul_px (-798500009/2000000000) (-3746298749/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3232602361/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3478378937/10000000000) := imul_nn (3232602361/10000000000) (3478378937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-308527329/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-223709309/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (732381729/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3319031149/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp77 rp78 h1 h2
  have hx4r : (241908366015258171/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (969782220322041649/51200000000000000) := imul_nn (241908366015258171/12800000000000000) (969782220322041649/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (51503/1048576) (95953/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9/128) (22225/1048576) (by norm_num) hx4
  have hc4r : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990181693/10000000000) := cos_encl2 _ (9/128) (isub (4979079759/5000000000) (9990181693/10000000000) (imul_nn (4986525133/5000000000) (1995058189/2000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3722687/2500000000) (3722687/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (456988093/5000000000) := sin_encl2 _ (9/128) (iadd (490957579/10000000000) (456988093/5000000000) (imul_nn (351193989/5000000000) (702545787/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-211430399/10000000000) (211430399/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4979079759/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9990181693/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (490957579/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (456988093/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2093444449/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4386321057/10000000000) := imul_nn (2093444449/5000000000) (4386321057/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (206422163/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (200646651/5000000000) := imul_nn (206422163/10000000000) (200646651/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2788933/7812500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1040652937/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3135949079/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3720324451/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp79 rp80 h1 h2
  have hx5r : (561693831439175283/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2251764583287794509/102400000000000000) := imul_nn (561693831439175283/25600000000000000) (2251764583287794509/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3241785/1048576) (3293383/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3191/1024) (25799/1048576) (by norm_num) hx5
  have hc5r : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2496877259/2500000000) := cos_encl2 _ (3191/1024) (isub (-1250377903/1250000000) (-2496877259/2500000000) (imul_py (-1249597377/1250000000) (-2498438311/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-390263/625000000) (390263/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (249874549/5000000000) := sin_encl2 _ (3191/1024) (iadd (7753903/10000000000) (249874549/5000000000) (imul_nn (63428273/2500000000) (253789909/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-245959189/10000000000) (245959189/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1250377903/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2496877259/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (7753903/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (249874549/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3846962833/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3652588683/10000000000) := imul_px (-3846962833/10000000000) (-3652588683/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2835723/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (192193517/10000000000) := imul_nn (2835723/10000000000) (192193517/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-277128593/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (102004613/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1569392401/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (244532373/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp81 rp82 h1 h2
  have hx6r : (625324054760265229/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5013701346796433899/204800000000000000) := imul_nn (625324054760265229/25600000000000000) (5013701346796433899/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5848079/1048576) (5905393/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5739/1024) (28657/1048576) (by norm_num) hx6
  have hc6r : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3977752947/5000000000) := cos_encl2 _ (5739/1024) (isub (3804731717/5000000000) (3977752947/5000000000) (imul_nn (778103121/1000000000) (3891969059/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-5361493/312500000) (5361493/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6062687793/10000000000) := sin_encl2 _ (5739/1024) (iadd (-6490493637/10000000000) (-6062687793/10000000000) (imul_py (-6277762929/10000000000) (-6275418501/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-53182677/2500000000) (53182677/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3804731717/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3977752947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6490493637/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6062687793/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (248318627/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2745621841/10000000000) := imul_nn (248318627/1000000000) (2745621841/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2240013561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-989214497/5000000000) := imul_px (-2240013561/10000000000) (-989214497/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2206057677/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1627822453/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (898771241/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (967044487/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (679122642019978271/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6806307223861337541/256000000000000000) := imul_nn (679122642019978271/25600000000000000) (6806307223861337541/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1462981/1048576) (1525051/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1459/1024) (31035/1048576) (by norm_num) hx7
  have hc7r : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1747560221/10000000000) := cos_encl2 _ (1459/1024) (isub (580637217/5000000000) (1747560221/10000000000) (imul_nn (72704937/500000000) (290947183/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-146412153/5000000000) (146412153/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9936677581/10000000000) := sin_encl2 _ (1459/1024) (iadd (4923115859/5000000000) (9936677581/10000000000) (imul_nn (2472321987/2500000000) (9893621351/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-4305623/1000000000) (4305623/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (580637217/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1747560221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4923115859/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9936677581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5377351/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (110074169/2000000000) := imul_nn (5377351/156250000) (110074169/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1458994153/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1564712211/5000000000) := imul_nn (1458994153/5000000000) (1564712211/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2550208141/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3806015751/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3816759547/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1265878349/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp85 rp86 h1 h2
  have hx8r : (725725098045936449/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29093466609655051457/1024000000000000000) := imul_nn (725725098045936449/25600000000000000) (29093466609655051457/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3372107/1048576) (3438517/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6651/2048) (33205/1048576) (by norm_num) hx8
  have hc8r : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9905429607/10000000000) := cos_encl2 _ (6651/2048) (isub (-4988700913/5000000000) (-9905429607/10000000000) (imul_py (-4971954307/5000000000) (-9938922819/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-8373303/2500000000) (8373303/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185563941/2500000000) := sin_encl2 _ (6651/2048) (iadd (-686284363/5000000000) (-185563941/2500000000) (imul_py (-1057677401/10000000000) (-1057147089/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-12595653/400000000) (12595653/400000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4988700913/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9905429607/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-686284363/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185563941/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-725684731/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-675121289/2500000000) := imul_px (-725684731/2500000000) (-675121289/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-79864653/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-101179391/5000000000) := imul_px (-79864653/2000000000) (-101179391/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-352530783/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (221106119/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1708718141/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2430577307/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp87 rp88 h1 h2
  have hx9r : (191707844372503529/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30741369061523520001/1024000000000000000) := imul_nn (191707844372503529/6400000000000000) (30741369061523520001/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5055821/1048576) (5125811/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9943/2048) (34995/1048576) (by norm_num) hx9
  have hc9r : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (875719499/5000000000) := cos_encl2 _ (9943/2048) (isub (544972559/5000000000) (875719499/5000000000) (imul_nn (1420296351/10000000000) (284217553/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-330351233/10000000000) (330351233/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4922785391/5000000000) := sin_encl2 _ (9943/2048) (iadd (-9945937619/10000000000) (-4922785391/5000000000) (imul_py (-9898510473/10000000000) (-1236624741/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-23713573/5000000000) (23713573/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (544972559/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (875719499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9945937619/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4922785391/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (34507449/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (475131399/10000000000) := imul_nn (34507449/1250000000) (475131399/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2698139793/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-77927211/312500000) := imul_px (-2698139793/10000000000) (-77927211/312500000) hp9 hs9 (by norm_num)
  have hS9 : (-76471191/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (790330997/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (719296489/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1183741931/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp89 rp90 h1 h2
  have hx10r : (80360219745459539/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16107734018046088779/512000000000000000) := imul_nn (80360219745459539/2560000000000000) (16107734018046088779/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6561953/1048576) (6635359/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1611/256) (36703/1048576) (by norm_num) hx10
  have hc10r : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5001472921/5000000000) := cos_encl2 _ (1611/256) (isub (4994985677/5000000000) (5001472921/5000000000) (imul_nn (999339577/1000000000) (4999760713/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-107013/312500000) (107013/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (447843201/10000000000) := sin_encl2 _ (1611/256) (iadd (-126118699/5000000000) (447843201/10000000000) (imul_nn (19554587/2000000000) (24458217/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-350010333/10000000000) (350010333/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4994985677/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5001472921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-126118699/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (447843201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2368993819/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2549048929/10000000000) := imul_nn (2368993819/10000000000) (2549048929/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-16069403/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (22824761/2000000000) := imul_px (-16069403/2500000000) (22824761/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (573130657/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4129710923/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (655018877/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2481607667/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp91 rp92 h1 h2
  have hx11r : (418432725103152233/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33548952761734488633/1024000000000000000) := imul_nn (418432725103152233/12800000000000000) (33548952761734488633/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (668009/524288) (706199/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (671/512) (19095/524288) (by norm_num) hx11
  have hc11r : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (117006397/400000000) := cos_encl2 _ (671/512) (isub (554891413/2500000000) (117006397/400000000) (imul_nn (128575473/500000000) (2573216117/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-2749561/78125000) (2749561/78125000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2439244209/2500000000) := sin_encl2 _ (671/512) (iadd (9563130499/10000000000) (2439244209/2500000000) (imul_nn (4828424573/5000000000) (9663258189/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-93718647/10000000000) (93718647/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (554891413/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (117006397/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9563130499/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2439244209/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (495903613/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (704405951/10000000000) := imul_nn (495903613/10000000000) (704405951/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (427326037/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2349571553/10000000000) := imul_nn (427326037/2000000000) (2349571553/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2788426241/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2417058437/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1395824531/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (241558961/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp94 rp95 h1 h2
  have hx12r : (867232420775684987/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34766328937196401963/1024000000000000000) := imul_nn (867232420775684987/25600000000000000) (34766328937196401963/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2579849/1048576) (2658935/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1279/512) (39543/1048576) (by norm_num) hx12
  have hc12r : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-970970413/1250000000) := cos_encl2 _ (1279/512) (isub (-1028251539/1250000000) (-970970413/1250000000) (imul_py (-3999865987/5000000000) (-3997021821/5000000000) pt93.1 hd12.1 (by norm_num)) (imul_px (-113140169/5000000000) (113140169/5000000000) pt93.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3151018197/5000000000) := sin_encl2 _ (1279/512) (iadd (1138882333/2000000000) (3151018197/5000000000) (imul_nn (2998045353/5000000000) (6000357353/10000000000) pt93.2 hd12.1 (by norm_num)) (imul_nx (-301679041/10000000000) (301679041/10000000000) pt93.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1028251539/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-970970413/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1138882333/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3151018197/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1881160409/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-821821277/5000000000) := imul_px (-1881160409/10000000000) (-821821277/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (60246283/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (360294299/2500000000) := imul_nn (60246283/500000000) (360294299/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (113408229/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (39880929/125000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1998287361/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (98005569/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp97 rp98 h1 h2
  have hx13r : (895167325753749051/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3588620646025685813/102400000000000000) := imul_nn (895167325753749051/25600000000000000) (3588620646025685813/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (465497/131072) (475687/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7353/2048) (5095/131072) (by norm_num) hx13
  have hc13r : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8627444/9765625) := cos_encl2 _ (7353/2048) (isub (-286830767/312500000) (-8627444/9765625) (imul_py (-450497357/500000000) (-450157003/500000000) pt96.1 hd13.1 (by norm_num)) (imul_nx (-42159351/2500000000) (42159351/2500000000) pt96.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3984790483/10000000000) := sin_encl2 _ (7353/2048) (iadd (-4688533201/10000000000) (-3984790483/10000000000) (imul_py (-4338300651/10000000000) (-4335023033/10000000000) pt96.2 hd13.1 (by norm_num)) (imul_nx (-7004651/200000000) (7004651/200000000) pt96.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-286830767/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8627444/9765625) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4688533201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3984790483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1000788199/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1778144959/10000000000) := imul_px (-1000788199/5000000000) (-1778144959/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-204485939/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-20050747/250000000) := imul_px (-204485939/2000000000) (-20050747/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-547155283/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1412329361/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2974145027/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (683790817/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp100 rp101 h1 h2
  have hx14r : (11512887600442471/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4615381387332447829/128000000000000000) := imul_nn (11512887600442471/320000000000000) (4615381387332447829/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4782951/1048576) (4867225/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (589/128) (42137/1048576) (by norm_num) hx14
  have hc14r : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-88215009/1250000000) := cos_encl2 _ (589/128) (isub (-188172737/1250000000) (-88215009/1250000000) (imul_py (-221199497/2000000000) (-1105104483/10000000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-399384411/10000000000) (399384411/10000000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-494309059/500000000) := sin_encl2 _ (589/128) (iadd (-998309477/1000000000) (-494309059/500000000) (imul_py (-9938650289/10000000000) (-9930625661/10000000000) pt99.2 hd14.1 (by norm_num)) (imul_nx (-44444481/10000000000) (44444481/10000000000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-188172737/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-88215009/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998309477/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-494309059/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-157073681/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-135613237/10000000000) := imul_px (-157073681/5000000000) (-135613237/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-52082513/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1899757551/10000000000) := imul_px (-52082513/250000000) (-1899757551/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-176057241/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (319179031/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (890844507/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (714113797/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-259332963/5000000000) (286093017/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1214471613/1000000000) (6098123861/1250000000) hT hI14 (by norm_num)
  have e3 := icmul (-1099515767/2500000000) (-949292659/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (112937299/156250000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (11864647901/2500000000) := iadd (112937299/156250000) (11864647901/2500000000) (iadd (2906512551/2500000000) (24678588461/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1924388171/1000000000) (17443882121/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1450543651/10000000000) (-33406669/1000000000) hM hI14 (by norm_num)
  have f3 := icmul (-364577591/125000000) (-13298302857/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3843395347/5000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (12015158263/2500000000) := isub (3843395347/5000000000) (12015158263/2500000000) (isub (-945490751/500000000) (4723606443/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (50854963/10000000000) (63811183/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-28464314039/10000000000) (-3237379811/1250000000) hT hi14 (by norm_num)
  have hY := iadd (-7103364769/2500000000) (-12885708061/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-858444481/2000000000) (-231098729/1250000000) hT hr14 (by norm_num)
  have v2 := imul_nx (712409081/10000000000) (846340837/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-2569281621/5000000000) (-2561198913/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-116833639741/625000000) (-1860762329101/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25561523437/10000000000) (8539428711/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (25234400273/10000000000) (14681191887/2500000000) hw hr14 (by norm_num)
  have g2 := imul_px (-711607851/1000000000) (-1214017429/2500000000) hwi hi14 (by norm_num)
  have hZ := iadd (18118321763/10000000000) (6733587229/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-536527801/5000000000) (-346648093/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (88374932133/2500000000) (194719665941/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-97628096871/2500000000) (-2830771013/80000000) g3 g4 (by norm_num)
  have hPR2 : (404430847/200000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (61985968153/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6642911653/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (48523686241/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (404430847/200000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6642911653/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (5/8) (13991/1024) (3501117/16777216) (404430847/200000000) (6642911653/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp102 rp103 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6619671273/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3270106291/5000000000) := imul_px (-6619671273/10000000000) (-3270106291/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-441908917/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-11947841/400000000) := imul_px (-441908917/10000000000) (-11947841/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3380328727/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1729893709/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-441908917/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-11947841/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4103125541/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1961988353/5000000000) := imul_px (-4103125541/10000000000) (-1961988353/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3154302351/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (334600813/1000000000) := imul_nn (3154302351/10000000000) (334600813/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-361398407/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-58023661/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1356196717/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (609462421/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp106 rp107 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1064582417/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (874677997/2000000000) := imul_nn (1064582417/2500000000) (874677997/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (97753309/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (146104881/2500000000) := imul_nn (97753309/2500000000) (146104881/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1767766427/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3909200697/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (310340667/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3631731629/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1923475249/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-468258297/1250000000) := imul_px (-1923475249/5000000000) (-468258297/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-91259073/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (5975433/10000000000) := imul_px (-91259073/5000000000) (5975433/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-77854411/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (163134321/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (730222131/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1818853531/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp110 rp111 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (533596123/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (570979313/2000000000) := imul_nn (533596123/2000000000) (570979313/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1047140873/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1887153311/10000000000) := imul_px (-1047140873/5000000000) (-1887153311/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2356562971/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1509015443/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (413303389/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1750553751/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (43825041/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (91475141/2500000000) := imul_nn (43825041/2500000000) (91475141/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (606874779/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (393192863/1250000000) := imul_nn (606874779/2000000000) (393192863/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (506372627/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (67678629/200000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3860980673/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (979219331/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2883397461/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1379896637/5000000000) := imul_px (-2883397461/10000000000) (-1379896637/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-29006311/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-77062757/2000000000) := imul_px (-29006311/500000000) (-77062757/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-175767163/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (9752159/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3280854453/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (451078287/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp116 rp117 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (229130439/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (651124763/10000000000) := imul_nn (229130439/5000000000) (651124763/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-668123929/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2544699939/10000000000) := imul_px (-668123929/2500000000) (-2544699939/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (13340819/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1275262939/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (608358737/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1966082931/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (3221546803606660201/102400000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (120263/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (163/2048) (36807/1048576) (by norm_num) hx10
  have hc10r : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998126027/5000000000) := cos_encl2 _ (163/2048) (isub (9934294733/10000000000) (4998126027/5000000000) (imul_nn (9962202787/10000000000) (1246043/1250000) pt54.1 hd10.1 (by norm_num)) (imul_px (-13954027/5000000000) (13954027/5000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (22899323/200000000) := sin_encl2 _ (163/2048) (iadd (222330447/5000000000) (22899323/200000000) (imul_nn (158913723/2000000000) (795058429/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-349907721/10000000000) (349907721/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4998126027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (22899323/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (305261353/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (159208947/625000000) := imul_nn (305261353/1250000000) (159208947/625000000) hp10 hc10 (by norm_num)
  have hi10 : (54654221/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (291771523/10000000000) := imul_nn (54654221/5000000000) (291771523/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (79650543/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3822606091/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (717667179/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1128927227/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp120 rp121 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (16774476380854449547/512000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1411701/1048576) (1488267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (177/128) (38283/1048576) (by norm_num) hx11
  have hc11r : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2227449481/10000000000) := cos_encl2 _ (177/128) (isub (1508877461/10000000000) (2227449481/10000000000) (imul_nn (1867540723/10000000000) (1868786219/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-179331631/5000000000) (179331631/5000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (989205859/1000000000) := sin_encl2 _ (177/128) (iadd (2437263581/2500000000) (989205859/1000000000) (imul_nn (9817282801/10000000000) (9823830113/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-68228477/10000000000) (68228477/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2227449481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (989205859/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (699979/20000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (536390731/10000000000) := imul_nn (699979/20000000) (536390731/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2261327869/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1191050253/5000000000) := imul_nn (2261327869/10000000000) (1191050253/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (724701719/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2179498411/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (372374381/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (57999437/125000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp122 rp123 h1 h2
  have hx12r : (34766328937170798433/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17421680521669928823/512000000000000000) := imul_nn (34766328937170798433/1024000000000000000) (17421680521669928823/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1329365/524288) (1368875/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2635/1024) (19755/524288) (by norm_num) hx12
  have hc12r : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4109554441/5000000000) := cos_encl2 _ (2635/1024) (isub (-1726141549/2000000000) (-4109554441/5000000000) (imul_py (-2106974927/2500000000) (-8421916919/10000000000) pt60.1 hd12.1 (by norm_num)) (imul_px (-202808037/10000000000) (202808037/10000000000) pt60.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5699986209/10000000000) := sin_encl2 _ (2635/1024) (iadd (5061044339/10000000000) (5699986209/10000000000) (imul_nn (2689302419/5000000000) (538242571/1000000000) pt60.2 hd12.1 (by norm_num)) (imul_nx (-317560499/10000000000) (317560499/10000000000) pt60.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1726141549/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4109554441/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5061044339/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5699986209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1973707927/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-903999951/5000000000) := imul_px (-1973707927/10000000000) (-903999951/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (556652053/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1303497731/10000000000) := imul_nn (556652053/5000000000) (1303497731/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (925098949/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (63774923/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2046149577/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5943452691/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1036342499/10000000000) (-45170847/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (55913435023/10000000000) (81385833627/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5921123781/2500000000) (-2711999853/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (155962987/50000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (59328468027/10000000000) := iadd (155962987/50000000) (59328468027/10000000000) (iadd (13719273131/2500000000) (81024466851/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (315992661/250000000) (34931717591/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-301815957/1250000000) (-1598554357/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1669956159/1250000000) (3910493193/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-56148479/400000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (959463839/400000000) := isub (-56148479/400000000) (959463839/400000000) (isub (14238260797/10000000000) (37346245247/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (706249961/10000000000) (400909423/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (7605584837/5000000000) (4462315719/2500000000) hT hi12 (by norm_num)
  have hY := iadd (3183483927/2000000000) (9325540861/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13513345973/5000000000) (-6175714509/2500000000) hT hr12 (by norm_num)
  have v2 := imul_py (-264772977/5000000000) (-6795069/156250000) hM hi12 (by norm_num)
  have hYI := isub (-2659180753/1000000000) (-12086656041/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-469389123917/2500000000) (-467279627323/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6404571533/2500000000) (29954223633/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (168968304081/5000000000) (37057481389/1000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2852094313/10000000000) (1952263127/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (13631548099/400000000) (23404958759/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-184752777/312500000) (-4631785881/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-244739063193/10000000000) (-208089731099/10000000000) hw hi12 (by norm_num)
  have hZI := isub (40435528447/2000000000) (234479763/9765625) g3 g4 (by norm_num)
  have hPR2 : (96934579/40000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (843286081/156250000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1208695547/1000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (9737477847/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (96934579/40000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1208695547/1000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (39/64) (7011/512) (3836687/16777216) (96934579/40000000) (1208695547/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13991/1024) ≤ t) (h4 : t ≤ (7011/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13991/1024) ≤ t ∧ t ≤ (7011/512) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (4848911101600582437/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2429827441456003587/256000000000000000) := imul_nn (4848911101600582437/512000000000000000) (2429827441456003587/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1670999/524288) (1682089/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6549/2048) (5545/524288) (by norm_num) hx2
  have hc2r : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9977738677/10000000000) := cos_encl2 _ (6549/2048) (isub (-4995085173/5000000000) (-9977738677/10000000000) (imul_py (-4992116857/5000000000) (-9983675309/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-742079/1250000000) (742079/1250000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961277/1250000000) := sin_encl2 _ (6549/2048) (iadd (-666913079/10000000000) (-56961277/1250000000) (imul_py (-112263469/2000000000) (-11225719/200000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-52797867/5000000000) (52797867/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4995085173/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9977738677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-666913079/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-56961277/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1637091069/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6469761507/10000000000) := imul_px (-1637091069/2500000000) (-6469761507/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-437148681/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-73869619/2500000000) := imul_px (-437148681/10000000000) (-73869619/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (862908931/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3530238493/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-437148681/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-73869619/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3r : (7685342265371243699/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7702370755858351989/512000000000000000) := imul_nn (7685342265371243699/512000000000000000) (7702370755858351989/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (80087/32768) (81193/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (315/128) (553/32768) (by norm_num) hx3
  have hc3r : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1532859361/2000000000) := cos_encl2 _ (315/128) (isub (-984726051/1250000000) (-1532859361/2000000000) (imul_py (-7771605959/10000000000) (-3885249627/5000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-106202449/10000000000) (106202449/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1606044631/2500000000) := sin_encl2 _ (315/128) (iadd (6160971699/10000000000) (1606044631/2500000000) (imul_nn (6292127037/10000000000) (3146511593/5000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-65577669/5000000000) (65577669/5000000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-984726051/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1532859361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6160971699/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1606044631/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-806658601/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1928596533/5000000000) := imul_px (-806658601/2000000000) (-1928596533/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (310061809/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1644530621/5000000000) := imul_nn (310061809/1000000000) (1644530621/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-581657281/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-326954573/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2663469409/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1496791383/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp128 rp129 h1 h2
  have hx4r : (9697822203207670689/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (485965488290889429/25600000000000000) := imul_nn (9697822203207670689/512000000000000000) (485965488290889429/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95561/1048576) (139959/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (115/1024) (22199/1048576) (by norm_num) hx4
  have hc4r : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9960730187/10000000000) := cos_encl2 _ (115/1024) (isub (991105203/1000000000) (9960730187/10000000000) (imul_nn (9934777679/10000000000) (4968502269/5000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-23725649/10000000000) (23725649/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (332765041/2500000000) := sin_encl2 _ (115/1024) (iadd (910064001/10000000000) (332765041/2500000000) (imul_nn (112043651/1000000000) (224137531/2000000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-210372509/10000000000) (210372509/10000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (991105203/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9960730187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (910064001/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (332765041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2083541323/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4279677089/10000000000) := imul_nn (2083541323/5000000000) (4279677089/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (47829331/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (571896597/10000000000) := imul_nn (47829331/1250000000) (571896597/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (717085073/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (988180629/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3046104057/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3565479363/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (22517645832852439497/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1128376920408171489/51200000000000000) := imul_nn (22517645832852439497/1024000000000000000) (1128376920408171489/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (823143/262144) (835993/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6481/2048) (6425/262144) (by norm_num) hx5
  have hc5r : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997747111/2000000000) := cos_encl2 _ (6481/2048) (isub (-200059823/200000000) (-1997747111/2000000000) (imul_py (-4998682369/5000000000) (-9994361967/10000000000) pt39.1 hd5.1 (by norm_num)) (imul_nx (-1406603/2500000000) (1406603/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (15537553/10000000000) := sin_encl2 _ (6481/2048) (iadd (-474590821/10000000000) (15537553/10000000000) (imul_py (-22956111/1000000000) (-114746079/5000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-245029711/10000000000) (245029711/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-200059823/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1997747111/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-474590821/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (15537553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3751415621/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-91325931/250000000) := imul_px (-3751415621/10000000000) (-91325931/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-5562047/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (5827039/10000000000) := imul_px (-5562047/312500000) (5827039/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10374391/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (74921319/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2868118553/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1785653201/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp132 rp133 h1 h2
  have hx6r : (25068506733956649911/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2512405127752826679/102400000000000000) := imul_nn (25068506733956649911/1024000000000000000) (2512405127752826679/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1476239/262144) (1490545/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (11589/2048) (7153/262144) (by norm_num) hx6
  have hc6r : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4136066029/5000000000) := cos_encl2 _ (11589/2048) (isub (1590006093/2000000000) (4136066029/5000000000) (imul_nn (4054785597/5000000000) (8112591329/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-159540729/10000000000) (159540729/10000000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5623326583/10000000000) := sin_encl2 _ (11589/2048) (iadd (-6068232167/10000000000) (-5623326583/10000000000) (imul_py (-730858463/1250000000) (-2922345523/5000000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-221364463/10000000000) (221364463/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1590006093/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4136066029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6068232167/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5623326583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (518864613/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1388039183/5000000000) := imul_nn (518864613/2000000000) (1388039183/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2036462659/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-229381603/1250000000) := imul_px (-2036462659/10000000000) (-229381603/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2428332809/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1537881821/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (415827947/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (868126789/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp134 rp135 h1 h2
  have hx7r : (27225228895419816589/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3410694013758261561/128000000000000000) := imul_nn (27225228895419816589/1024000000000000000) (3410694013758261561/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (762521/524288) (793447/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3039/2048) (15463/524288) (by norm_num) hx7
  have hc7r : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (116182257/1000000000) := cos_encl2 _ (3039/2048) (isub (286902361/5000000000) (116182257/1000000000) (imul_nn (433812443/5000000000) (434001203/5000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-73455041/2500000000) (73455041/2500000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199757153/200000000) := sin_encl2 _ (3039/2048) (iadd (9932324213/10000000000) (199757153/200000000) (imul_nn (9957924497/10000000000) (4981128683/5000000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-6400071/2500000000) (6400071/2500000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (286902361/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (116182257/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9932324213/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (199757153/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (85025191/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (44367857/1250000000) := imul_nn (85025191/5000000000) (44367857/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (36793779/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (305134261/1000000000) := imul_nn (36793779/125000000) (305134261/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (2598383191/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1715353249/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1887579107/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1196899047/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp136 rp137 h1 h2
  have hx8r : (29093466609629503891/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14578964648723576997/512000000000000000) := imul_nn (29093466609629503891/1024000000000000000) (14578964648723576997/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3438117/1048576) (3504603/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (1695/512) (33243/1048576) (by norm_num) hx8
  have hc8r : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2449837157/2500000000) := cos_encl2 _ (1695/512) (isub (-9910920633/10000000000) (-2449837157/2500000000) (imul_py (-9857611553/10000000000) (-2463164427/2500000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-1332727/250000000) (1332727/250000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-136815469/1000000000) := sin_encl2 _ (1695/512) (iadd (-997015673/5000000000) (-136815469/1000000000) (imul_py (-1681515533/10000000000) (-1680670503/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-312515813/10000000000) (312515813/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9910920633/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2449837157/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-997015673/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-136815469/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-697804571/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2671564643/10000000000) := imul_px (-697804571/2500000000) (-2671564643/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-140395049/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-372995577/10000000000) := imul_px (-140395049/2500000000) (-372995577/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-192835093/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (151828371/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1606789009/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4414600611/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (7685342265374489611/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15404741511710485221/512000000000000000) := imul_nn (7685342265374489611/256000000000000000) (15404741511710485221/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5125569/1048576) (5195327/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10079/2048) (34879/1048576) (by norm_num) hx9
  have hc9r : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1200094651/5000000000) := cos_encl2 _ (10079/2048) (isub (1748253927/10000000000) (1200094651/5000000000) (imul_nn (259205963/1250000000) (82991821/400000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-325393777/10000000000) (325393777/10000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-77663739/80000000) := sin_encl2 _ (10079/2048) (iadd (-9851407901/10000000000) (-77663739/80000000) (imul_py (-9782393549/10000000000) (-9776981727/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-4313397/625000000) (4313397/625000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1748253927/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1200094651/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9851407901/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-77663739/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (442795017/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (629150087/10000000000) := imul_nn (442795017/10000000000) (629150087/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-5043559/19531250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-307352347/1250000000) := imul_px (-5043559/19531250) (-307352347/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (62489981/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (694145971/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (63127581/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (391156367/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (3221546803606660201/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8071712043493755159/256000000000000000) := imul_nn (3221546803606660201/102400000000000000) (8071712043493755159/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (46649/1048576) (120263/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (163/2048) (36807/1048576) (by norm_num) hx10
  have hc10r : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998126027/5000000000) := cos_encl2 _ (163/2048) (isub (9934294733/10000000000) (4998126027/5000000000) (imul_nn (9962202787/10000000000) (1246043/1250000) pt54.1 hd10.1 (by norm_num)) (imul_px (-13954027/5000000000) (13954027/5000000000) pt54.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (22899323/200000000) := sin_encl2 _ (163/2048) (iadd (222330447/5000000000) (22899323/200000000) (imul_nn (158913723/2000000000) (795058429/10000000000) pt54.2 hd10.1 (by norm_num)) (imul_px (-349907721/10000000000) (349907721/10000000000) pt54.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9934294733/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4998126027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (222330447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (22899323/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2355790821/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1228662209/5000000000) := imul_nn (2355790821/10000000000) (1228662209/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (52722819/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (140730409/5000000000) := imul_nn (52722819/5000000000) (140730409/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (521150149/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (96140409/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (92090181/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2237242653/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp142 rp143 h1 h2
  have hx11r : (16774476380854449547/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16811643757595632893/512000000000000000) := imul_nn (16774476380854449547/512000000000000000) (16811643757595632893/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1411701/1048576) (1488267/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (177/128) (38283/1048576) (by norm_num) hx11
  have hc11r : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2227449481/10000000000) := cos_encl2 _ (177/128) (isub (1508877461/10000000000) (2227449481/10000000000) (imul_nn (1867540723/10000000000) (1868786219/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-179331631/5000000000) (179331631/5000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (989205859/1000000000) := sin_encl2 _ (177/128) (iadd (2437263581/2500000000) (989205859/1000000000) (imul_nn (9817282801/10000000000) (9823830113/10000000000) pt57.2 hd11.1 (by norm_num)) (imul_px (-68228477/10000000000) (68228477/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1508877461/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2227449481/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2437263581/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (989205859/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (168559507/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (16145797/312500000) := imul_nn (168559507/5000000000) (16145797/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2178169977/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2294501167/10000000000) := imul_nn (2178169977/10000000000) (2294501167/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2942869759/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (545285233/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (116595657/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (226587191/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-852008177/5000000000) (-1103576159/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (19913206019/5000000000) (62054796723/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (1854154577/5000000000) (177603767/312500000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (20915352419/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (16658635277/2500000000) := iadd (20915352419/5000000000) (16658635277/2500000000) (iadd (9530598921/2500000000) (15237805141/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2010434121/500000000) (59734293259/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-177021243/1000000000) (-273271071/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (23959869747/10000000000) (25239512837/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (16062253867/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (18772317971/5000000000) := isub (16062253867/10000000000) (18772317971/5000000000) (isub (2581360419/625000000) (61504505689/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-201822463/10000000000) (-12641963/1000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (14880261791/5000000000) (31419429067/10000000000) hT hi11 (by norm_num)
  have hY := iadd (29558701119/10000000000) (31293009437/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4606086059/10000000000) (7074886423/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-896289519/10000000000) (-816813741/10000000000) hM hi11 (by norm_num)
  have hYI := isub (27114499/50000000) (3985587971/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-93876115799/500000000) (-373816865921/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3736000061/1250000000) (17116699219/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-48502550683/5000000000) (-63010386627/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (6510114533/10000000000) (7854857267/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-90494986833/10000000000) (-689444117/125000000) g1 g2 (by norm_num)
  have g3 := imul_nn (40303253/400000000) (884360803/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-430797714509/10000000000) (-203559168561/5000000000) hw hi11 (by norm_num)
  have hZI := isub (408125918447/10000000000) (86513287223/2000000000) g3 g4 (by norm_num)
  have hPR2 : (6374658009/2500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (5143734563/1000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7584264457/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (19055102249/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6374658009/2500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7584264457/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (39/64) (5/8) (7011/512) (972885/4194304) (6374658009/2500000000) (7584264457/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_G4x_c25
end EM

#print axioms EM.RB2_G4x_c25.tile0
#print axioms EM.RB2_G4x_c25.tile1
#print axioms EM.RB2_G4x_c25.tile2
#print axioms EM.RB2_G4x_c25.tile3
#print axioms EM.RB2_G4x_c25.tile4
#print axioms EM.RB2_G4x_c25.tile5
