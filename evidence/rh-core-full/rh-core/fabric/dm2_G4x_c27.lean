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
namespace RB2_G4x_c27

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

theorem pt0 : ((-9946461197/10000000000) ≤ Real.cos (3323/1024) ∧ Real.cos (3323/1024) ≤ (-2486615299/2500000000)) ∧ ((-1033397153/10000000000) ≤ Real.sin (3323/1024) ∧ Real.sin (3323/1024) ≤ (-32293661/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-102745309/125000000) ≤ Real.cos (5193/2048) ∧ Real.cos (5193/2048) ≤ (-8219624719/10000000000)) ∧ ((5695416531/10000000000) ≤ Real.sin (5193/2048) ∧ Real.sin (5193/2048) ≤ (1423854133/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2446613673/2500000000) ≤ Real.cos (53/256) ∧ Real.cos (53/256) ≤ (9786454693/10000000000)) ∧ ((1027777281/5000000000) ≤ Real.sin (53/256) ∧ Real.sin (53/256) ≤ (2055554563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9911921967/10000000000) ≤ Real.cos (3353/1024) ∧ Real.cos (3353/1024) ≤ (-4955960983/5000000000)) ∧ ((-662156123/5000000000) ≤ Real.sin (3353/1024) ∧ Real.sin (3353/1024) ≤ (-264862449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4382090277/5000000000) ≤ Real.cos (11839/2048) ∧ Real.cos (11839/2048) ≤ (1752836111/2000000000)) ∧ ((-192620411/400000000) ≤ Real.sin (11839/2048) ∧ Real.sin (11839/2048) ≤ (-2407755137/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-113497503/2500000000) ≤ Real.cos (1655/1024) ∧ Real.cos (1655/1024) ≤ (-453990011/10000000000)) ∧ ((9989689337/10000000000) ≤ Real.sin (1655/1024) ∧ Real.sin (1655/1024) ≤ (4994844669/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4760819381/5000000000) ≤ Real.cos (3535/1024) ∧ Real.cos (3535/1024) ≤ (-9521638761/10000000000)) ∧ ((-305587881/1000000000) ≤ Real.sin (3535/1024) ∧ Real.sin (3535/1024) ≤ (-3055878809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3512446107/10000000000) ≤ Real.cos (5193/1024) ∧ Real.cos (5193/1024) ≤ (878111527/2500000000)) ∧ ((-4681418651/5000000000) ≤ Real.sin (5193/1024) ∧ Real.sin (5193/1024) ≤ (-9362837301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9722042391/10000000000) ≤ Real.cos (121/512) ∧ Real.cos (121/512) ≤ (1215255299/1250000000)) ∧ ((2341344003/10000000000) ≤ Real.sin (121/512) ∧ Real.sin (121/512) ≤ (585336001/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((244071841/10000000000) ≤ Real.cos (3167/2048) ∧ Real.cos (3167/2048) ≤ (122035921/5000000000)) ∧ ((9997021003/10000000000) ≤ Real.sin (3167/2048) ∧ Real.sin (3167/2048) ≤ (2499255251/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1842964487/2000000000) ≤ Real.cos (5617/2048) ∧ Real.cos (5617/2048) ≤ (-4607411217/5000000000)) ∧ ((1942102437/5000000000) ≤ Real.sin (5617/2048) ∧ Real.sin (5617/2048) ≤ (31073639/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1910202431/2500000000) ≤ Real.cos (3935/1024) ∧ Real.cos (3935/1024) ≤ (-7640809723/10000000000)) ∧ ((-6451203513/10000000000) ≤ Real.sin (3935/1024) ∧ Real.sin (3935/1024) ≤ (-806400439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-2492562121/2500000000) ≤ Real.cos (103/32) ∧ Real.cos (103/32) ≤ (-9970248483/10000000000)) ∧ ((-77080813/1000000000) ≤ Real.sin (103/32) ∧ Real.sin (103/32) ≤ (-770808129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-997029013/1250000000) ≤ Real.cos (1277/512) ∧ Real.cos (1277/512) ≤ (-7976232103/10000000000)) ∧ ((3015780223/5000000000) ≤ Real.sin (1277/512) ∧ Real.sin (1277/512) ≤ (6031560447/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((197623967/200000000) ≤ Real.cos (79/512) ∧ Real.cos (79/512) ≤ (9881198351/10000000000)) ∧ ((307370731/2000000000) ≤ Real.sin (79/512) ∧ Real.sin (79/512) ≤ (192106707/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9974244733/10000000000) ≤ Real.cos (6581/2048) ∧ Real.cos (6581/2048) ≤ (-2493561183/2500000000)) ∧ ((-71724613/1000000000) ≤ Real.sin (6581/2048) ∧ Real.sin (6581/2048) ≤ (-717246129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4208709593/5000000000) ≤ Real.cos (2925/512) ∧ Real.cos (2925/512) ≤ (8417419187/10000000000)) ∧ ((-2699400593/5000000000) ≤ Real.sin (2925/512) ∧ Real.sin (2925/512) ≤ (-1079760237/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((139119927/5000000000) ≤ Real.cos (395/256) ∧ Real.cos (395/256) ≤ (55647971/2000000000)) ∧ ((9996128379/10000000000) ≤ Real.sin (395/256) ∧ Real.sin (395/256) ≤ (499806419/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4866669179/5000000000) ≤ Real.cos (1727/512) ∧ Real.cos (1727/512) ≤ (-9733338357/10000000000)) ∧ ((-458786417/2000000000) ≤ Real.sin (1727/512) ∧ Real.sin (1727/512) ≤ (-573483021/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((2719357233/10000000000) ≤ Real.cos (10215/2048) ∧ Real.cos (10215/2048) ≤ (1359678617/5000000000)) ∧ ((-9623154173/10000000000) ≤ Real.sin (10215/2048) ∧ Real.sin (10215/2048) ≤ (-2405788543/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((4944655183/5000000000) ≤ Real.cos (305/2048) ∧ Real.cos (305/2048) ≤ (9889310367/10000000000)) ∧ ((14837589/100000000) ≤ Real.sin (305/2048) ∧ Real.sin (305/2048) ≤ (1483758901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((143718859/1250000000) ≤ Real.cos (2981/2048) ∧ Real.cos (2981/2048) ≤ (1149750873/10000000000)) ∧ ((4966841877/5000000000) ≤ Real.sin (2981/2048) ∧ Real.sin (2981/2048) ≤ (1986736751/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-2202108931/2500000000) ≤ Real.cos (339/128) ∧ Real.cos (339/128) ≤ (-8808435723/10000000000)) ∧ ((4734074367/10000000000) ≤ Real.sin (339/128) ∧ Real.sin (339/128) ≤ (9246239/19531250)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-8230631701/10000000000) ≤ Real.cos (7671/2048) ∧ Real.cos (7671/2048) ≤ (-82306317/100000000)) ∧ ((-5679498377/10000000000) ≤ Real.sin (7671/2048) ∧ Real.sin (7671/2048) ≤ (-709937297/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((493097653/10000000000) ≤ Real.cos (1219/256) ∧ Real.cos (1219/256) ≤ (246548827/5000000000)) ∧ ((-9987835337/10000000000) ≤ Real.sin (1219/256) ∧ Real.sin (1219/256) ≤ (-1248479417/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-9956988051/10000000000) ≤ Real.cos (207/64) ∧ Real.cos (207/64) ≤ (-199139761/200000000)) ∧ ((-926492833/10000000000) ≤ Real.sin (207/64) ∧ Real.sin (207/64) ≤ (-28952901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-8123943563/10000000000) ≤ Real.cos (5159/2048) ∧ Real.cos (5159/2048) ≤ (-4061971781/5000000000)) ∧ ((5694418/9765625) ≤ Real.sin (5159/2048) ∧ Real.sin (5159/2048) ≤ (5831084033/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((4913726553/5000000000) ≤ Real.cos (381/2048) ∧ Real.cos (381/2048) ≤ (9827453107/10000000000)) ∧ ((1849639273/10000000000) ≤ Real.sin (381/2048) ∧ Real.sin (381/2048) ≤ (924819637/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-9941296761/10000000000) ≤ Real.cos (13/4) ∧ Real.cos (13/4) ≤ (-248532419/250000000)) ∧ ((-540975673/5000000000) ≤ Real.sin (13/4) ∧ Real.sin (13/4) ≤ (-216390269/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((8629246653/10000000000) ≤ Real.cos (11783/2048) ∧ Real.cos (11783/2048) ≤ (4314623327/5000000000)) ∧ ((-1010665171/2000000000) ≤ Real.sin (11783/2048) ∧ Real.sin (11783/2048) ≤ (-2526662927/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-161170379/10000000000) ≤ Real.cos (1625/1024) ∧ Real.cos (1625/1024) ≤ (-80585189/5000000000)) ∧ ((9998701121/10000000000) ≤ Real.sin (1625/1024) ∧ Real.sin (1625/1024) ≤ (4999350561/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((3195065307/10000000000) ≤ Real.cos (10317/2048) ∧ Real.cos (10317/2048) ≤ (798766327/2500000000)) ∧ ((-4737920369/5000000000) ≤ Real.sin (10317/2048) ∧ Real.sin (10317/2048) ≤ (-9475840737/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((9798330893/10000000000) ≤ Real.cos (103/512) ∧ Real.cos (103/512) ≤ (4899165447/5000000000)) ∧ ((249772137/1250000000) ≤ Real.sin (103/512) ∧ Real.sin (103/512) ≤ (1998177097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((605054421/10000000000) ≤ Real.cos (3093/2048) ∧ Real.cos (3093/2048) ≤ (302527211/5000000000)) ∧ ((9981678673/10000000000) ≤ Real.sin (3093/2048) ∧ Real.sin (3093/2048) ≤ (4990839337/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-2487967043/2500000000) ≤ Real.cos (6635/2048) ∧ Real.cos (6635/2048) ≤ (-9951868171/10000000000)) ∧ ((-122494891/1250000000) ≤ Real.sin (6635/2048) ∧ Real.sin (6635/2048) ≤ (-979959127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((-102150821/125000000) ≤ Real.cos (647/256) ∧ Real.cos (647/256) ≤ (-8172065679/10000000000)) ∧ ((5763448839/10000000000) ≤ Real.sin (647/256) ∧ Real.sin (647/256) ≤ (144086221/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((9807970773/10000000000) ≤ Real.cos (201/1024) ∧ Real.cos (201/1024) ≤ (4903985387/5000000000)) ∧ ((1950310053/10000000000) ≤ Real.sin (201/1024) ∧ Real.sin (201/1024) ≤ (975155027/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-9927349/10000000) ≤ Real.cos (6681/2048) ∧ Real.cos (6681/2048) ≤ (-9927348999/10000000000)) ∧ ((-601610721/5000000000) ≤ Real.sin (6681/2048) ∧ Real.sin (6681/2048) ≤ (-1203221441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((4348763231/5000000000) ≤ Real.cos (11811/2048) ∧ Real.cos (11811/2048) ≤ (8697526463/10000000000)) ∧ ((-616859909/1250000000) ≤ Real.sin (11811/2048) ∧ Real.sin (11811/2048) ≤ (-4934879271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-2392410201/2500000000) ≤ Real.cos (7037/2048) ∧ Real.cos (7037/2048) ≤ (-9569640803/10000000000)) ∧ ((-90689497/312500000) ≤ Real.sin (7037/2048) ∧ Real.sin (7037/2048) ≤ (-2902063903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((1675965777/5000000000) ≤ Real.cos (10351/2048) ∧ Real.cos (10351/2048) ≤ (670386311/2000000000)) ∧ ((-9421494301/10000000000) ≤ Real.sin (10351/2048) ∧ Real.sin (10351/2048) ≤ (-94214943/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((4880847369/5000000000) ≤ Real.cos (7/32) ∧ Real.cos (7/32) ≤ (9761694739/10000000000)) ∧ ((217009581/1000000000) ≤ Real.sin (7/32) ∧ Real.sin (7/32) ≤ (2170095811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((106158107/2500000000) ≤ Real.cos (1565/1024) ∧ Real.cos (1565/1024) ≤ (424632429/10000000000)) ∧ ((9990980297/10000000000) ≤ Real.sin (1565/1024) ∧ Real.sin (1565/1024) ≤ (4995490149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-9139189357/10000000000) ≤ Real.cos (2789/1024) ∧ Real.cos (2789/1024) ≤ (-2284797339/2500000000)) ∧ ((507370949/1250000000) ≤ Real.sin (2789/1024) ∧ Real.sin (2789/1024) ≤ (4058967593/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-388267223/500000000) ≤ Real.cos (3915/1024) ∧ Real.cos (3915/1024) ≤ (-7765344459/10000000000)) ∧ ((-3150374003/5000000000) ≤ Real.sin (3915/1024) ∧ Real.sin (3915/1024) ≤ (-1260149601/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((1285627969/10000000000) ≤ Real.cos (9915/2048) ∧ Real.cos (9915/2048) ≤ (128562797/1000000000)) ∧ ((-99170137/100000000) ≤ Real.sin (9915/2048) ∧ Real.sin (9915/2048) ≤ (-9917013699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 40 64 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 39 64 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-208317349/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6586974103/10000000000) := imul_px (-208317349/312500000) (-6586974103/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-727608003/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-5197727/80000000) := imul_px (-727608003/10000000000) (-5197727/80000000) hp2 hs2 (by norm_num)
  have hS2 : (104182651/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3413025897/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-727608003/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-5197727/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4380741591/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4255978991/10000000000) := imul_px (-4380741591/10000000000) (-4255978991/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (586042269/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (763634493/2500000000) := imul_nn (586042269/2000000000) (763634493/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1046896759/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-421476547/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1101301671/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2404822097/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (857410199/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (880149437/2000000000) := imul_nn (857410199/2000000000) (880149437/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (856874653/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (968871567/10000000000) := imul_nn (856874653/10000000000) (968871567/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (810038559/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3557794091/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (611895599/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (105427927/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-195770727/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-951346221/2500000000) := imul_px (-195770727/500000000) (-951346221/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-71282489/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-462471233/10000000000) := imul_px (-71282489/1250000000) (-462471233/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-42203769/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-247590793/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2489218083/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2911222431/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3001573111/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (313409061/1000000000) := imul_nn (3001573111/10000000000) (313409061/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-109493477/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5063097/31250000) := imul_px (-109493477/625000000) (-5063097/31250000) hp6 hs6 (by norm_num)
  have hS6 : (2326312807/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2886499817/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (737322451/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1291031391/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-195779001/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-48012133/5000000000) := imul_px (-195779001/10000000000) (-48012133/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3143633523/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3245445007/10000000000) := imul_nn (3143633523/10000000000) (3245445007/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1065266903/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2790475551/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1940477987/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2268238199/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1438125997/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-55112629/200000000) := imul_px (-1438125997/5000000000) (-55112629/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-963981567/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-660019/7812500) := imul_px (-963981567/10000000000) (-660019/7812500) hp8 hs8 (by norm_num)
  have hS8 : (-186429547/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (34844101/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2916974407/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1845826039/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (22746727/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1030489179/10000000000) := imul_nn (22746727/250000000) (1030489179/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1322654327/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2523515623/10000000000) := imul_px (-1322654327/5000000000) (-2523515623/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (41037723/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6658333/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (271665753/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (233627291/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (616649121/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1289545863/5000000000) := imul_nn (616649121/2500000000) (1289545863/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (553016477/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (132726191/2000000000) := imul_nn (553016477/10000000000) (132726191/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (164421711/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1822212503/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (82468223/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (183176741/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (14983131/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (26618021/2500000000) := imul_nn (14983131/10000000000) (26618021/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (601476607/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (250039417/1000000000) := imul_nn (601476607/2500000000) (250039417/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2645730507/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (375089709/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1615294329/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (216608079/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-110415091/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2089982421/10000000000) := imul_px (-110415091/500000000) (-2089982421/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (169591537/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (482574599/5000000000) := imul_nn (169591537/2000000000) (482574599/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (437428687/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1660914669/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4078546343/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2648655389/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72169980070868874063/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (72169980070868874063/2048000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4009039/1048576) (4049841/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3935/1024) (20401/1048576) (by norm_num) hx13
  have hc13r : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7513849541/10000000000) := cos_encl2 _ (3935/1024) (isub (-3883161879/5000000000) (-7513849541/10000000000) (imul_py (-1910202431/2500000000) (-305574543/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-62757017/5000000000) (62757017/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1575330903/2500000000) := sin_encl2 _ (3935/1024) (iadd (-3299931209/5000000000) (-1575330903/2500000000) (imul_py (-6451203513/10000000000) (-6449982517/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-29731781/2000000000) (29731781/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3883161879/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7513849541/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3299931209/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1575330903/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-352571561/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-409636237/2500000000) := imul_px (-352571561/2000000000) (-409636237/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1498085753/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-687064727/5000000000) := imul_px (-1498085753/10000000000) (-687064727/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-662714559/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (22369721/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (258046059/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (980795331/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-9437227/10000000000) (55916541/1000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (3545235333/1000000000) (53959068133/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-4583430293/2000000000) (-5325271081/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6262882319/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (33217149219/10000000000) := iadd (6262882319/5000000000) (33217149219/10000000000) (iadd (35442916103/10000000000) (54518233543/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1822982783/1000000000) (153835523/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-827546061/5000000000) (-524156057/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19475114789/10000000000) (-8931841451/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (341083593/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (21437877957/10000000000) := isub (341083593/5000000000) (21437877957/10000000000) (isub (-4295378929/2500000000) (61336349/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (133131777/2000000000) (743705637/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-10302265501/5000000000) (-9439423937/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-19938872117/10000000000) (-18135142237/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-24246180983/10000000000) (-22511591407/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (55824009/1000000000) (9875077/156250000) hM hi13 (by norm_num)
  have hYI := isub (-24878185911/10000000000) (-23069831497/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1894204254151/10000000000) (-94494325757/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (167709589/78125000) (25788574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (309666400167/10000000000) (33392127537/1000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-3863349563/10000000000) (-147490999/500000000) hwi hi13 (by norm_num)
  have hZ := iadd (76450762651/2500000000) (33097145539/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-909231787/2000000000) (-3517436157/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (259694872517/10000000000) (141884020321/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-288314199577/10000000000) (-131606154337/5000000000) g3 g4 (by norm_num)
  have hPR2 : (23553611721/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (11327049293/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10368914987/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (1287588501/400000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23553611721/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10368914987/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (37/64) (19/32) (3521/256) (3808217/16777216) (23553611721/10000000000) (10368914987/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (2429827441449623577/256000000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364027/1048576) (3386181/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (103/32) (11077/1048576) (by norm_num) hx2
  have hc2r : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4980774733/5000000000) := cos_encl2 _ (103/32) (isub (-4989195593/5000000000) (-4980774733/5000000000) (imul_py (-2492562121/2500000000) (-1246211521/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-4071351/5000000000) (4071351/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133088181/2000000000) := sin_encl2 _ (103/32) (iadd (-109516543/1250000000) (-133088181/2000000000) (imul_py (-77080813/1000000000) (-770765119/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-52662107/5000000000) (52662107/5000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4980774733/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133088181/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-826483273/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6529600871/10000000000) := imul_px (-826483273/1250000000) (-6529600871/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-72567683/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-872367/20000000) := imul_px (-72567683/1250000000) (-872367/20000000) hp2 hs2 (by norm_num)
  have hS2 : (423516727/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3470399129/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-72567683/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-872367/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (3851185377922792479/256000000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2632933/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1277/512) (17637/1048576) (by norm_num) hx3
  have hc3r : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1968413313/2500000000) := cos_encl2 _ (1277/512) (isub (-8077682673/10000000000) (-1968413313/2500000000) (imul_py (-997029013/1250000000) (-7975103821/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-101450569/10000000000) (101450569/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (385357519/625000000) := sin_encl2 _ (1277/512) (iadd (92133553/156250000) (385357519/625000000) (imul_nn (6030707249/10000000000) (6031560447/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-134159857/10000000000) (134159857/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1968413313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (385357519/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2103614633/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2015581647/5000000000) := imul_px (-2103614633/5000000000) (-2015581647/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3018922049/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3211391183/10000000000) := imul_nn (3018922049/10000000000) (3211391183/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-16381909/200000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112152833/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (487676117/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2775207683/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (4859654882902507269/256000000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (69809/524288) (91983/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (79/512) (11087/524288) (by norm_num) hx4
  have hc4r : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9913697849/10000000000) := cos_encl2 _ (79/512) (isub (2461622371/2500000000) (9913697849/10000000000) (imul_nn (4939494491/5000000000) (9881198351/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-16249749/5000000000) (16249749/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218226141/1250000000) := sin_encl2 _ (79/512) (iadd (1327554553/10000000000) (218226141/1250000000) (imul_nn (61460401/400000000) (192106707/1250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-13059717/625000000) (13059717/625000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9913697849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (218226141/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (423059007/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4352739817/10000000000) := imul_nn (423059007/1000000000) (4352739817/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (570389997/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (47907533/625000000) := imul_nn (570389997/10000000000) (47907533/625000000) hp4 hs4 (by norm_num)
  have hS4 : (170574731/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (947993913/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1504385291/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3541728211/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (11283769204068933837/512000000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1671941/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6581/2048) (12795/524288) (by norm_num) hx5
  have hc5r : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990754089/2000000000) := cos_encl2 _ (6581/2048) (isub (-1998349757/2000000000) (-1990754089/2000000000) (imul_py (-9974244733/10000000000) (-9971274497/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-4376013/2500000000) (4376013/2500000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236807913/5000000000) := sin_encl2 _ (6581/2048) (iadd (-960662843/10000000000) (-236807913/5000000000) (imul_py (-71724613/1000000000) (-717032539/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-243416713/10000000000) (243416713/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990754089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236807913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3842626909/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1866476721/5000000000) := imul_px (-3842626909/10000000000) (-1866476721/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-92362933/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-17761971/1000000000) := imul_px (-92362933/2500000000) (-17761971/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-431132289/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5902221/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (52786377/200000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3364108501/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (12562025638751345331/512000000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (3009483/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2925/512) (14283/524288) (by norm_num) hx6
  have hc6r : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1712899379/2000000000) := cos_encl2 _ (2925/512) (isub (8267217931/10000000000) (1712899379/2000000000) (imul_nn (8414295639/10000000000) (8417419187/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-36769427/2500000000) (36769427/2500000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161483903/312500000) := sin_encl2 _ (2925/512) (iadd (-35175713/62500000) (-161483903/312500000) (imul_py (-2699400593/5000000000) (-539679779/1000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-114656447/5000000000) (114656447/5000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1712899379/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-161483903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (11097707/40000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1477899083/5000000000) := imul_nn (11097707/40000000) (1477899083/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-121399201/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-867087843/5000000000) := imul_px (-121399201/625000000) (-867087843/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2343294461/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (376852547/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (348465817/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (325986563/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (13642776055020251169/512000000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1649027/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (395/256) (31107/1048576) (by norm_num) hx7
  have hc7r : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57478447/1000000000) := cos_encl2 _ (395/256) (isub (-18427197/10000000000) (57478447/1000000000) (imul_nn (139058709/5000000000) (55647971/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-59308923/2000000000) (59308923/2000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004382629/10000000000) := sin_encl2 _ (395/256) (iadd (9983475491/10000000000) (10004382629/10000000000) (imul_nn (499586487/500000000) (499806419/500000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-8254249/10000000000) (8254249/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (57478447/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10004382629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-5803401/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (181020723/10000000000) := imul_px (-5803401/10000000000) (181020723/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1525000431/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1575373613/5000000000) := imul_nn (1525000431/5000000000) (1575373613/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (116874553/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3195841099/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (234183281/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4780680041/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (14578964648710774911/512000000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1751823/524288) (1785073/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1727/512) (16625/524288) (by norm_num) hx8
  have hc8r : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655705073/10000000000) := cos_encl2 _ (1727/512) (isub (-980607819/1000000000) (-9655705073/10000000000) (imul_py (-4866669179/5000000000) (-1945688981/2000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-9092479/1250000000) (9092479/1250000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1984137847/10000000000) := sin_encl2 _ (1727/512) (iadd (-2602573043/10000000000) (-1984137847/10000000000) (imul_py (-458786417/2000000000) (-458555761/2000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-154320479/5000000000) (154320479/5000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9655705073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1984137847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-713223877/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-27193389/100000000) := imul_px (-713223877/2500000000) (-27193389/100000000) hp8 hc8 (by norm_num)
  have hi8 : (-378585037/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-139698323/2500000000) := imul_px (-378585037/5000000000) (-139698323/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-16106389/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (476502199/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1494881211/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4221886749/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (3851185377924419031/128000000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1298771/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10215/2048) (8749/262144) (by norm_num) hx9
  have hc9r : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3040527949/10000000000) := cos_encl2 _ (10215/2048) (isub (599168001/2500000000) (3040527949/10000000000) (imul_nn (2717842719/10000000000) (1359678617/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-64234143/2000000000) (64234143/2000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9527036703/10000000000) := sin_encl2 _ (10215/2048) (iadd (-485695607/500000000) (-9527036703/10000000000) (imul_py (-9623154173/10000000000) (-961779467/1000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-90757967/10000000000) (90757967/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3040527949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9527036703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (628227399/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (412418103/5000000000) := imul_nn (628227399/10000000000) (412418103/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-527039157/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-499454701/2000000000) := imul_px (-527039157/2000000000) (-499454701/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (112822951/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (260267681/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (354566637/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (431153311/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16179114155928931857/512000000000000000) := imul_nn (1614342408697469421/51200000000000000) (16179114155928931857/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (119473/1048576) (192847/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (305/2048) (36687/1048576) (by norm_num) hx10
  have hc10r : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941223307/10000000000) := cos_encl2 _ (305/2048) (isub (4915672283/5000000000) (9941223307/10000000000) (imul_nn (4941628753/5000000000) (9889310367/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-2595647/500000000) (2595647/500000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (36595213/200000000) := sin_encl2 _ (305/2048) (iadd (1136849/10000000) (36595213/200000000) (imul_nn (1482850749/10000000000) (1483758901/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-346001749/10000000000) (346001749/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9941223307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (36595213/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2416783173/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1266660093/5000000000) := imul_nn (2416783173/10000000000) (1266660093/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (279465083/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (93255517/2000000000) := imul_nn (279465083/10000000000) (93255517/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (632401531/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3834658591/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (15850793/250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2190890829/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (8405821878791404887/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33697622268648042939/1024000000000000000) := imul_nn (8405821878791404887/256000000000000000) (33697622268648042939/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (744079/524288) (782193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2981/2048) (19057/524288) (by norm_num) hx11
  have hc11r : (787918401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510823817/10000000000) := cos_encl2 _ (2981/2048) (isub (787918401/10000000000) (1510823817/10000000000) (imul_nn (229798269/2000000000) (1149750873/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-22567059/625000000) (22567059/625000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9885330013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987737647/5000000000) := sin_encl2 _ (2981/2048) (iadd (9885330013/10000000000) (4987737647/5000000000) (imul_nn (620445097/625000000) (1986736751/2000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-41791539/10000000000) (41791539/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (787918401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1510823817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9885330013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4987737647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (182760479/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (363820549/10000000000) := imul_nn (182760479/10000000000) (363820549/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2292937501/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2402188031/10000000000) := imul_nn (2292937501/10000000000) (2402188031/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2712366603/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (209923957/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2926969221/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (229653943/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (17421680521657098693/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34920393149483313329/1024000000000000000) := imul_nn (17421680521657098693/512000000000000000) (34920393149483313329/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2737611/1048576) (2816565/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (339/128) (39477/1048576) (by norm_num) hx12
  have hc12r : (-2246666277/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8623963857/10000000000) := cos_encl2 _ (339/128) (isub (-2246666277/2500000000) (-8623963857/10000000000) (imul_py (-2202108931/2500000000) (-8802193241/10000000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-22278673/1250000000) (22278673/1250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (687359/1562500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5065696127/10000000000) := sin_encl2 _ (339/128) (iadd (687359/1562500) (5065696127/10000000000) (imul_nn (4730719359/10000000000) (9246239/19531250) pt66.2 hd12.1 (by norm_num)) (imul_nx (-331621759/10000000000) (331621759/10000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2246666277/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8623963857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (687359/1562500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5065696127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2055109811/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-379411589/2000000000) := imul_px (-2055109811/10000000000) (-379411589/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (967692257/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (579222753/5000000000) := imul_nn (967692257/10000000000) (579222753/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (82157099/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (460284239/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1947330739/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2875762183/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (17982859945156259589/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3604523332041952879/102400000000000000) := imul_nn (17982859945156259589/512000000000000000) (3604523332041952879/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (971691/262144) (992085/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (7671/2048) (10197/262144) (by norm_num) hx13
  have hc13r : (-8451555487/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8003481067/10000000000) := cos_encl2 _ (7671/2048) (isub (-8451555487/10000000000) (-8003481067/10000000000) (imul_py (-8230631701/10000000000) (-8224404853/10000000000) pt69.1 hd13.1 (by norm_num)) (imul_nx (-110461893/5000000000) (110461893/5000000000) pt69.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5999657341/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5355042613/10000000000) := sin_encl2 _ (7671/2048) (iadd (-5999657341/10000000000) (-5355042613/10000000000) (imul_py (-5679498377/10000000000) (-5675201577/10000000000) pt69.2 hd13.1 (by norm_num)) (imul_nx (-80039741/2500000000) (80039741/2500000000) pt69.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8451555487/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8003481067/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5999657341/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5355042613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-115189561/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-52398569/312500000) := imul_px (-115189561/625000000) (-52398569/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-1308346889/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-140237263/1250000000) := imul_px (-1308346889/10000000000) (-140237263/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-148222023/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (624666987/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2586314589/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2314813131/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp73 rp74 h1 h2
  have hx14r : (231280386724074969/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4635834081636973007/128000000000000000) := imul_nn (231280386724074969/6400000000000000) (4635834081636973007/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1237747/262144) (1258765/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1219/256) (10509/262144) (by norm_num) hx14
  have hc14r : (92302553/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (35739861/400000000) := cos_encl2 _ (1219/256) (isub (92302553/10000000000) (35739861/400000000) (imul_nn (30793839/625000000) (246548827/5000000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-400398871/10000000000) (400398871/10000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-10007602959/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2490010497/2500000000) := sin_encl2 _ (1219/256) (iadd (-10007602959/10000000000) (-2490010497/2500000000) (imul_py (-9987835337/10000000000) (-997980961/1000000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-9883811/5000000000) (9883811/5000000000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (92302553/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (35739861/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-10007602959/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2490010497/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (9241907/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (46614347/2500000000) := imul_nn (9241907/5000000000) (46614347/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2088414959/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-997261521/5000000000) := imul_px (-2088414959/10000000000) (-997261521/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-116729237/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1297799/16000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (49789963/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (131755161/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-164759639/5000000000) (237106263/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (3408959283/5000000000) (7232637803/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (64693349/2500000000) (326300429/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1686793171/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (39247804973/10000000000) := iadd (1686793171/2500000000) (39247804973/10000000000) (iadd (811049911/1250000000) (36637401541/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16019491871/10000000000) (347861659/312500000) hT hS14 (by norm_num)
  have f2 := imul_py (-267627671/2500000000) (-97246021/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-14618904713/5000000000) (-6980830647/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (12098322759/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (20719946599/5000000000) := isub (12098322759/10000000000) (20719946599/5000000000) (isub (-15824999829/10000000000) (3050520943/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-37874157/5000000000) (-7220239/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-14330320029/5000000000) (-5462344159/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-7184097093/2500000000) (-13659470517/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (253105507/10000000000) (2558872729/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (779110563/10000000000) (424209289/5000000000) hM hi14 (by norm_num)
  have hYI := isub (-595313071/10000000000) (889881083/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-942928280831/5000000000) (-938700122833/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6418762207/2500000000) (15010223389/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-274712413/78125000) (-1735075847/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-6269515013/10000000000) (-5120947649/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-41432703877/10000000000) (-8591099343/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (23728641/5000000000) (55975341/1000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (374451804903/10000000000) (393845105391/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-393797648109/10000000000) (-373892051493/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20160019963/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (53564861663/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1108051007/1250000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (39512001809/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20160019963/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1108051007/1250000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (39/64) (14053/1024) (3501117/16777216) (20160019963/10000000000) (1108051007/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7011/512) ≤ t) (h4 : t ≤ (14053/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7011/512) ≤ t ∧ t ≤ (14053/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2r : (2429827441449623577/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4870398664210700101/512000000000000000) := imul_nn (2429827441449623577/256000000000000000) (4870398664210700101/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3364027/1048576) (3386181/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (103/32) (11077/1048576) (by norm_num) hx2
  have hc2r : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4980774733/5000000000) := cos_encl2 _ (103/32) (isub (-4989195593/5000000000) (-4980774733/5000000000) (imul_py (-2492562121/2500000000) (-1246211521/1250000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-4071351/5000000000) (4071351/5000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-133088181/2000000000) := sin_encl2 _ (103/32) (iadd (-109516543/1250000000) (-133088181/2000000000) (imul_py (-77080813/1000000000) (-770765119/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-52662107/5000000000) (52662107/5000000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4989195593/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4980774733/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-109516543/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-133088181/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-102197551/156250000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1291852821/2000000000) := imul_px (-102197551/156250000) (-1291852821/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-14357197/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-431484937/10000000000) := imul_px (-14357197/250000000) (-431484937/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (54052449/156250000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (708147179/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-14357197/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-431484937/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3r : (3851185377922792479/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15438798492665442947/1024000000000000000) := imul_nn (3851185377922792479/256000000000000000) (15438798492665442947/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2597659/1048576) (2632933/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1277/512) (17637/1048576) (by norm_num) hx3
  have hc3r : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1968413313/2500000000) := cos_encl2 _ (1277/512) (isub (-8077682673/10000000000) (-1968413313/2500000000) (imul_py (-997029013/1250000000) (-7975103821/10000000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-101450569/10000000000) (101450569/10000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (385357519/625000000) := sin_encl2 _ (1277/512) (iadd (92133553/156250000) (385357519/625000000) (imul_nn (6030707249/10000000000) (6031560447/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-134159857/10000000000) (134159857/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8077682673/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1968413313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (92133553/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (385357519/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-516953119/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-792511081/2000000000) := imul_px (-516953119/1250000000) (-792511081/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (4748067/16000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3156735387/10000000000) := imul_nn (4748067/16000000) (3156735387/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-84533527/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-42181951/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (478650799/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (54505009/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (4859654882902507269/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (974079732841516067/51200000000000000) := imul_nn (4859654882902507269/256000000000000000) (974079732841516067/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (69809/524288) (91983/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (79/512) (11087/524288) (by norm_num) hx4
  have hc4r : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9913697849/10000000000) := cos_encl2 _ (79/512) (isub (2461622371/2500000000) (9913697849/10000000000) (imul_nn (4939494491/5000000000) (9881198351/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-16249749/5000000000) (16249749/5000000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (218226141/1250000000) := sin_encl2 _ (79/512) (iadd (1327554553/10000000000) (218226141/1250000000) (imul_nn (61460401/400000000) (192106707/1250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-13059717/625000000) (13059717/625000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461622371/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9913697849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1327554553/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (218226141/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (517492181/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1064867353/2500000000) := imul_nn (517492181/1250000000) (1064867353/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (279083871/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (93761943/1250000000) := imul_nn (279083871/5000000000) (93761943/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (216479327/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1918824951/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2951421737/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1737672997/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (11283769204068933837/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2261743098344891447/102400000000000000) := imul_nn (11283769204068933837/512000000000000000) (2261743098344891447/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1671941/524288) (1697531/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6581/2048) (12795/524288) (by norm_num) hx5
  have hc5r : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990754089/2000000000) := cos_encl2 _ (6581/2048) (isub (-1998349757/2000000000) (-1990754089/2000000000) (imul_py (-9974244733/10000000000) (-9971274497/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-4376013/2500000000) (4376013/2500000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-236807913/5000000000) := sin_encl2 _ (6581/2048) (iadd (-960662843/10000000000) (-236807913/5000000000) (imul_py (-71724613/1000000000) (-717032539/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-243416713/10000000000) (243416713/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1998349757/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990754089/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-960662843/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-236807913/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3747199403/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3640249951/10000000000) := imul_px (-3747199403/10000000000) (-3640249951/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-90069199/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-34641747/2000000000) := imul_px (-90069199/2500000000) (-34641747/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-283530171/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (197399951/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2591144941/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3302137259/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (12562025638751345331/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5035919164214872817/204800000000000000) := imul_nn (12562025638751345331/512000000000000000) (5035919164214872817/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2980917/524288) (3009483/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (2925/512) (14283/524288) (by norm_num) hx6
  have hc6r : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1712899379/2000000000) := cos_encl2 _ (2925/512) (isub (8267217931/10000000000) (1712899379/2000000000) (imul_nn (8414295639/10000000000) (8417419187/10000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-36769427/2500000000) (36769427/2500000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-161483903/312500000) := sin_encl2 _ (2925/512) (iadd (-35175713/62500000) (-161483903/312500000) (imul_py (-2699400593/5000000000) (-539679779/1000000000) pt48.2 hd6.1 (by norm_num)) (imul_px (-114656447/5000000000) (114656447/5000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8267217931/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1712899379/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-35175713/62500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-161483903/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2697830437/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2874194269/10000000000) := imul_nn (2697830437/10000000000) (2874194269/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-472190411/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1686298601/10000000000) := imul_px (-472190411/2500000000) (-1686298601/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1207150133/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (153579711/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (702383297/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (807919329/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (13642776055020251169/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6836468831171708703/256000000000000000) := imul_nn (13642776055020251169/512000000000000000) (6836468831171708703/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1586813/1048576) (1649027/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (395/256) (31107/1048576) (by norm_num) hx7
  have hc7r : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (57478447/1000000000) := cos_encl2 _ (395/256) (isub (-18427197/10000000000) (57478447/1000000000) (imul_nn (139058709/5000000000) (55647971/2000000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-59308923/2000000000) (59308923/2000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10004382629/10000000000) := sin_encl2 _ (395/256) (iadd (9983475491/10000000000) (10004382629/10000000000) (imul_nn (499586487/500000000) (499806419/500000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-8254249/10000000000) (8254249/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18427197/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (57478447/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9983475491/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10004382629/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1125921/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (87799827/5000000000) := imul_px (-1125921/2000000000) (87799827/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (29586613/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1528195539/5000000000) := imul_nn (29586613/100000000) (1528195539/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2408670661/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1623596937/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3661044597/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (584028717/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (14578964648710774911/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29222391985239256531/1024000000000000000) := imul_nn (14578964648710774911/512000000000000000) (29222391985239256531/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1751823/524288) (1785073/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (1727/512) (16625/524288) (by norm_num) hx8
  have hc8r : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9655705073/10000000000) := cos_encl2 _ (1727/512) (isub (-980607819/1000000000) (-9655705073/10000000000) (imul_py (-4866669179/5000000000) (-1945688981/2000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-9092479/1250000000) (9092479/1250000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1984137847/10000000000) := sin_encl2 _ (1727/512) (iadd (-2602573043/10000000000) (-1984137847/10000000000) (imul_py (-458786417/2000000000) (-458555761/2000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-154320479/5000000000) (154320479/5000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-980607819/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9655705073/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2602573043/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1984137847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1380845723/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1316201783/5000000000) := imul_px (-1380845723/5000000000) (-1316201783/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-146592829/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-540929067/10000000000) := imul_px (-146592829/2000000000) (-540929067/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-70604157/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (153697577/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (732020113/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4131300669/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (3851185377924419031/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30877596985318420883/1024000000000000000) := imul_nn (3851185377924419031/128000000000000000) (30877596985318420883/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1298771/262144) (1316269/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10215/2048) (8749/262144) (by norm_num) hx9
  have hc9r : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3040527949/10000000000) := cos_encl2 _ (10215/2048) (isub (599168001/2500000000) (3040527949/10000000000) (imul_nn (2717842719/10000000000) (1359678617/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-64234143/2000000000) (64234143/2000000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9527036703/10000000000) := sin_encl2 _ (10215/2048) (iadd (-485695607/500000000) (-9527036703/10000000000) (imul_py (-9623154173/10000000000) (-961779467/1000000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-90757967/10000000000) (90757967/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (599168001/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3040527949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-485695607/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9527036703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (151756333/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (796998979/10000000000) := imul_nn (151756333/2500000000) (796998979/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-509252221/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2412992939/10000000000) := imul_px (-509252221/2000000000) (-2412992939/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (254004547/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1411789287/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (381819347/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (171830773/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10r : (1614342408697469421/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16179114155928931857/512000000000000000) := imul_nn (1614342408697469421/51200000000000000) (16179114155928931857/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (119473/1048576) (192847/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (305/2048) (36687/1048576) (by norm_num) hx10
  have hc10r : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941223307/10000000000) := cos_encl2 _ (305/2048) (isub (4915672283/5000000000) (9941223307/10000000000) (imul_nn (4941628753/5000000000) (9889310367/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-2595647/500000000) (2595647/500000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (36595213/200000000) := sin_encl2 _ (305/2048) (iadd (1136849/10000000) (36595213/200000000) (imul_nn (1482850749/10000000000) (1483758901/10000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-346001749/10000000000) (346001749/10000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4915672283/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9941223307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1136849/10000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (36595213/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2331377507/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2443796999/10000000000) := imul_nn (2331377507/10000000000) (2443796999/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (134794593/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (89960027/2000000000) := imul_nn (134794593/5000000000) (89960027/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1292691027/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1927793143/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (651408533/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (433621573/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11r : (8405821878791404887/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33697622268648042939/1024000000000000000) := imul_nn (8405821878791404887/256000000000000000) (33697622268648042939/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (744079/524288) (782193/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (2981/2048) (19057/524288) (by norm_num) hx11
  have hc11r : (787918401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1510823817/10000000000) := cos_encl2 _ (2981/2048) (isub (787918401/10000000000) (1510823817/10000000000) (imul_nn (229798269/2000000000) (1149750873/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-22567059/625000000) (22567059/625000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9885330013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987737647/5000000000) := sin_encl2 _ (2981/2048) (iadd (9885330013/10000000000) (4987737647/5000000000) (imul_nn (620445097/625000000) (1986736751/2000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-41791539/10000000000) (41791539/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (787918401/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1510823817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9885330013/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4987737647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (176039659/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (43805177/1250000000) := imul_nn (176039659/10000000000) (43805177/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2208617199/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1156924997/5000000000) := imul_nn (2208617199/10000000000) (1156924997/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2761421713/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2103013851/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (715006433/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4481957859/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (17421680521657098693/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34920393149483313329/1024000000000000000) := imul_nn (17421680521657098693/512000000000000000) (34920393149483313329/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2737611/1048576) (2816565/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (339/128) (39477/1048576) (by norm_num) hx12
  have hc12r : (-2246666277/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8623963857/10000000000) := cos_encl2 _ (339/128) (isub (-2246666277/2500000000) (-8623963857/10000000000) (imul_py (-2202108931/2500000000) (-8802193241/10000000000) pt66.1 hd12.1 (by norm_num)) (imul_px (-22278673/1250000000) (22278673/1250000000) pt66.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (687359/1562500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5065696127/10000000000) := sin_encl2 _ (339/128) (iadd (687359/1562500) (5065696127/10000000000) (imul_nn (4730719359/10000000000) (9246239/19531250) pt66.2 hd12.1 (by norm_num)) (imul_nx (-331621759/10000000000) (331621759/10000000000) pt66.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2246666277/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8623963857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (687359/1562500) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5065696127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-395369179/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1824812809/10000000000) := imul_px (-395369179/2000000000) (-1824812809/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (930839899/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (557164447/5000000000) := imul_nn (930839899/10000000000) (557164447/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (392287909/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2381214893/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3790865631/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5596286753/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-232540517/2500000000) (-294215931/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (51909685427/10000000000) (1200021633/156250000) hT hI12 (by norm_num)
  have e3 := icmul (-1186107537/500000000) (-5474438427/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (27257372619/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (54609414873/10000000000) := iadd (27257372619/10000000000) (54609414873/10000000000) (iadd (50979523359/10000000000) (76507168581/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1342934829/1250000000) (816972971/250000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2186049513/10000000000) (-1421574611/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2792519697/2500000000) (1671493341/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-241378697/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (4738977913/2000000000) := isub (-241378697/2000000000) (4738977913/2000000000) (isub (12165053243/10000000000) (34864968353/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (684304803/10000000000) (193051357/2500000000) hM hr12 (by norm_num)
  have u2 := imul_nn (12746325257/10000000000) (7646320287/5000000000) hT hi12 (by norm_num)
  have hY := iadd (671531503/500000000) (8032423001/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2712950719/1000000000) (-4997563517/2000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-17411389/400000000) (-174532481/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-6695110557/2500000000) (-1227626643/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-942911190987/5000000000) (-1877366065979/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1872138977/625000000) (2144317627/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (171292082219/5000000000) (372798023451/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (55765173/200000000) (238947509/625000000) hwi hi12 (by norm_num)
  have hZ := iadd (21585776443/625000000) (75324236719/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3391188399/5000000000) (-683260637/1250000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-210142636919/10000000000) (-43688180981/2500000000) hw hi12 (by norm_num)
  have hZI := isub (83985173563/5000000000) (204676551823/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10811684611/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (5050952473/1000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1529479211/1250000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (38506475623/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10811684611/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1529479211/1250000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (39/64) (5/8) (14053/1024) (230661/1048576) (10811684611/5000000000) (1529479211/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (28137/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (28137/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9751541109720093129/1024000000000000000) := imul_nn (4870398664197911871/512000000000000000) (9751541109720093129/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3385793/1048576) (3397183/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (207/64) (5695/1048576) (by norm_num) hx2
  have hc2r : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951809251/10000000000) := cos_encl2 _ (207/64) (isub (-2490504999/2500000000) (-9951809251/10000000000) (imul_py (-9956988051/10000000000) (-2489210299/2500000000) pt97.1 hd2.1 (by norm_num)) (imul_nx (-1006389/2000000000) (1006389/2000000000) pt97.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43620051/500000000) := sin_encl2 _ (207/64) (iadd (-49028549/500000000) (-43620051/500000000) (imul_py (-926492833/10000000000) (-926479167/10000000000) pt97.2 hd2.1 (by norm_num)) (imul_nx (-54078147/10000000000) (54078147/10000000000) pt97.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2490504999/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9951809251/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-49028549/500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-43620051/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1650254583/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-130464327/200000000) := imul_px (-1650254583/2500000000) (-130464327/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-649744431/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-35740113/625000000) := imul_px (-649744431/10000000000) (-35740113/625000000) hp2 hs2 (by norm_num)
  have hS2 : (849745417/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (69535673/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-649744431/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-35740113/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30911653966279624863/2048000000000000000) := imul_nn (7719399246319926217/512000000000000000) (30911653966279624863/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2650283/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5159/2048) (8875/1048576) (by norm_num) hx3
  have hc3r : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8074299097/10000000000) := cos_encl2 _ (5159/2048) (isub (-102166213/125000000) (-8074299097/10000000000) (imul_py (-8123943563/10000000000) (-4061826287/5000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-49353477/10000000000) (49353477/10000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5899843951/10000000000) := sin_encl2 _ (5159/2048) (iadd (5762115253/10000000000) (5899843951/10000000000) (imul_nn (5830875171/10000000000) (5831084033/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-34379959/5000000000) (34379959/5000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-102166213/125000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8074299097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5762115253/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5899843951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4257029633/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-516736277/1250000000) := imul_px (-4257029633/10000000000) (-516736277/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1475047653/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3072910529/10000000000) := imul_nn (1475047653/5000000000) (3072910529/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-171609593/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-328553283/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (18402807/80000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2501068721/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1950308221942769343/102400000000000000) := imul_nn (9740797328402358387/512000000000000000) (1950308221942769343/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (91979/524288) (103093/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (381/2048) (5557/524288) (by norm_num) hx4
  have hc4r : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4923528843/5000000000) := cos_encl2 _ (381/2048) (isub (980729651/1000000000) (4923528843/5000000000) (imul_nn (9826901089/10000000000) (9827453107/10000000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-19604579/10000000000) (19604579/10000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (195380179/1000000000) := sin_encl2 _ (381/2048) (iadd (1745372861/10000000000) (195380179/1000000000) (imul_nn (1849535377/10000000000) (924819637/5000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-26040629/2500000000) (26040629/2500000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (980729651/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4923528843/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1745372861/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (195380179/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2106875313/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2161740287/5000000000) := imul_nn (2106875313/5000000000) (2161740287/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (749907579/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (17156849/200000000) := imul_nn (749907579/10000000000) (17156849/200000000) hp4 hs4 (by norm_num)
  have hS4 : (3355702661/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (458296751/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1525129227/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3358911171/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4528475454218331363/204800000000000000) := imul_nn (22617430983423295851/1024000000000000000) (4528475454218331363/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3420689/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (13/4) (12817/1048576) (by norm_num) hx5
  have hc5r : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927329151/10000000000) := cos_encl2 _ (13/4) (isub (-2488630429/2500000000) (-9927329151/10000000000) (imul_py (-9941296761/10000000000) (-4970277053/5000000000) pt100.1 hd5.1 (by norm_num)) (imul_nx (-2644991/2000000000) (2644991/2000000000) pt100.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536569/16000000) := sin_encl2 _ (13/4) (iadd (-235052/1953125) (-1536569/16000000) (imul_py (-540975673/5000000000) (-1081870519/10000000000) pt100.2 hd5.1 (by norm_num)) (imul_nx (-60757447/5000000000) (60757447/5000000000) pt100.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2488630429/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9927329151/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-235052/1953125) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1536569/16000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3828310123/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-930759297/2500000000) := imul_px (-3828310123/10000000000) (-930759297/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-231414533/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-360161293/10000000000) := imul_px (-231414533/5000000000) (-360161293/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-236303731/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-2833159/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (646857347/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1499374939/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10082947237138965093/409600000000000000) := imul_nn (25179595821048731413/1024000000000000000) (10082947237138965093/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3009317/524288) (3023579/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11783/2048) (7131/524288) (by norm_num) hx6
  have hc6r : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8697978471/10000000000) := cos_encl2 _ (11783/2048) (isub (171194333/200000000) (8697978471/10000000000) (imul_nn (8628448467/10000000000) (4314623327/5000000000) pt101.1 hd6.1 (by norm_num)) (imul_nx (-68731817/10000000000) (68731817/10000000000) pt101.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-616936179/1250000000) := sin_encl2 _ (11783/2048) (iadd (-1034138971/2000000000) (-616936179/1250000000) (imul_py (-1010665171/2000000000) (-78950913/156250000) pt101.2 hd6.1 (by norm_num)) (imul_px (-117369/10000000) (117369/10000000) pt101.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (171194333/200000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8697978471/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1034138971/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-616936179/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (574517499/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (375233203/1250000000) := imul_nn (574517499/2000000000) (375233203/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-892260839/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-331263891/2000000000) := imul_px (-892260839/5000000000) (-331263891/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2399980033/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (736300611/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (80290771/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1342430423/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13688018465998602987/512000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (13688018465998602987/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1648521/1048576) (1679479/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1625/1024) (15479/1048576) (by norm_num) hx7
  have hc7r : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13552743/10000000000) := cos_encl2 _ (1625/1024) (isub (-308770453/10000000000) (-13552743/10000000000) (imul_py (-161170379/10000000000) (-161152817/10000000000) pt102.1 hd7.1 (by norm_num)) (imul_px (-73800037/5000000000) (73800037/5000000000) pt102.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500270077/2500000000) := sin_encl2 _ (1625/1024) (iadd (1249404063/1250000000) (2500270077/2500000000) (imul_nn (999761169/1000000000) (4999350561/5000000000) pt102.2 hd7.1 (by norm_num)) (imul_nx (-1189593/5000000000) (1189593/5000000000) pt102.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-308770453/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-13552743/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1249404063/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2500270077/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-97243147/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4140429/10000000000) := imul_px (-97243147/10000000000) (-4140429/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3053592687/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (787426801/2500000000) := imul_nn (3053592687/10000000000) (787426801/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1151368443/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (588212403/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3856500397/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4492137627/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58509246658270615599/2048000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (58509246658270615599/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3569969/1048576) (3603151/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7005/2048) (16591/1048576) (by norm_num) hx8
  have hc8r : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-76552527/80000000) := cos_encl2 _ (7005/2048) (isub (-2414340461/2500000000) (-76552527/80000000) (imul_py (-4806907781/5000000000) (-9612612157/10000000000) pt103.1 hd8.1 (by norm_num)) (imul_nx (-21773141/5000000000) (21773141/5000000000) pt103.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2599731859/10000000000) := sin_encl2 _ (7005/2048) (iadd (-18151899/62500000) (-2599731859/10000000000) (imul_py (-1376095051/5000000000) (-2751845597/10000000000) pt103.2 hd8.1 (by norm_num)) (imul_nx (-76056869/5000000000) (76056869/5000000000) pt103.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2414340461/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-76552527/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-18151899/62500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2599731859/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1404814631/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2694938679/10000000000) := imul_px (-1404814631/5000000000) (-2694938679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-42247651/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-146432641/2000000000) := imul_px (-42247651/500000000) (-146432641/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-63361547/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (30765417/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3011547377/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1879987211/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61823307932534292207/2048000000000000000) := imul_nn (7719399246323186513/256000000000000000) (61823307932534292207/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2632329/524288) (2649975/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10317/2048) (8823/524288) (by norm_num) hx9
  have hc9r : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (670905969/2000000000) := cos_encl2 _ (10317/2048) (isub (3035148349/10000000000) (670905969/2000000000) (imul_nn (1597306443/5000000000) (798766327/2500000000) pt104.1 hd9.1 (by norm_num)) (imul_nx (-159464537/10000000000) (159464537/10000000000) pt104.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2355182671/2500000000) := sin_encl2 _ (10317/2048) (iadd (-9529609013/10000000000) (-2355182671/2500000000) (imul_py (-4737920369/5000000000) (-9474498959/10000000000) pt104.2 hd9.1 (by norm_num)) (imul_px (-2150731/400000000) (2150731/400000000) pt104.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3035148349/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (670905969/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9529609013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2355182671/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (159117589/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (36400753/400000000) := imul_nn (159117589/2000000000) (36400753/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-103407917/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2469408051/10000000000) := imul_px (-103407917/400000000) (-2469408051/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (288695569/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1156142161/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (106587363/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1290566371/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32393918380799285253/1024000000000000000) := imul_nn (3235822831183217483/102400000000000000) (32393918380799285253/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (192495/1048576) (229393/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (103/512) (18449/1048576) (by norm_num) hx10
  have hc10r : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9833487497/10000000000) := cos_encl2 _ (103/512) (isub (97616577/100000000) (9833487497/10000000000) (imul_nn (9796814303/10000000000) (4899165447/5000000000) pt105.1 hd10.1 (by norm_num)) (imul_px (-35156603/10000000000) (35156603/10000000000) pt105.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085286119/5000000000) := sin_encl2 _ (103/512) (iadd (456368169/2500000000) (1085286119/5000000000) (imul_nn (1997867817/10000000000) (1998177097/10000000000) pt105.2 hd10.1 (by norm_num)) (imul_px (-172395141/10000000000) (172395141/10000000000) pt105.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (97616577/100000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9833487497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (456368169/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1085286119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (47993049/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (78308309/312500000) := imul_nn (47993049/200000000) (78308309/312500000) hp10 hc10 (by norm_num)
  have hi10 : (448745501/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (276563271/5000000000) := imul_nn (448745501/10000000000) (276563271/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2688348019/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3662008049/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (875094953/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1843692913/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67469579290752863031/2048000000000000000) := imul_nn (16848811134311170001/512000000000000000) (67469579290752863031/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (801429/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3093/2048) (9621/524288) (by norm_num) hx11
  have hc11r : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788224227/10000000000) := cos_encl2 _ (3093/2048) (isub (421782741/10000000000) (788224227/10000000000) (imul_nn (302476273/5000000000) (302527211/5000000000) pt106.1 hd11.1 (by norm_num)) (imul_px (-36633961/2000000000) (36633961/2000000000) pt106.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992781787/10000000000) := sin_encl2 _ (3093/2048) (iadd (9968894921/10000000000) (9992781787/10000000000) (imul_nn (4989999017/5000000000) (4990839337/5000000000) pt106.2 hd11.1 (by norm_num)) (imul_px (-11103113/10000000000) (11103113/10000000000) pt106.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (421782741/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788224227/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9968894921/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9992781787/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (12229251/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (189811789/10000000000) := imul_nn (12229251/1250000000) (189811789/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2312320679/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2406355597/10000000000) := imul_nn (2312320679/10000000000) (2406355597/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2786182027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1925909919/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (199213477/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (425004851/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-156480181/1000000000) (-544176177/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (21871460877/5000000000) (3649402311/625000000) hT hI11 (by norm_num)
  have e3 := icmul (134521761/1250000000) (2087929679/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (2703393377/625000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (59390014301/10000000000) := iadd (2703393377/625000000) (59390014301/10000000000) (iadd (5272264993/1250000000) (28651042311/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38236539087/10000000000) (52919265031/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-26977847/156250000) (-1245084231/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (25435527469/10000000000) (26469911567/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (13011711751/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2921031977/1000000000) := isub (13011711751/10000000000) (2921031977/1000000000) (isub (19740811659/5000000000) (54645847239/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-60243/7812500) (-38216409/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (31733439943/10000000000) (16530182479/5000000000) hT hi11 (by norm_num)
  have hY := iadd (31656328903/10000000000) (33022148549/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (671319001/5000000000) (325972553/1250000000) hT hr11 (by norm_num)
  have v2 := imul_py (-488790981/5000000000) (-180650053/2000000000) hM hi11 (by norm_num)
  have hYI := isub (2245888267/10000000000) (1792681193/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1890013468267/10000000000) (-94285015583/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (25731811523/10000000000) (601071167/200000000) hT h2s (by norm_num)
  have g1 := imul_py (-7174936753/2000000000) (-18448561937/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (5950019989/10000000000) (1446390967/2000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-935145743/312500000) (-5608303551/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2013957/80000000) (557082/9765625) hwi hr11 (by norm_num)
  have g4 := imul_py (-454804448777/10000000000) (-54504297813/1250000000) hw hi11 (by norm_num)
  have hZI := isub (436286127129/10000000000) (91074980149/2000000000) g3 g4 (by norm_num)
  have hPR2 : (13258258879/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (21738437777/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1452422849/1000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (7884296373/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13258258879/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1452422849/1000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (19/32) (39/64) (28137/2048) (4040111/16777216) (13258258879/5000000000) (1452422849/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28137/2048) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28137/2048) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (9751541109694488459/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (9751541109694488459/1024000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (849295/262144) (852081/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3323/1024) (1393/262144) (by norm_num) hx2
  have hc2r : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940829423/10000000000) := cos_encl2 _ (3323/1024) (isub (-9951952539/10000000000) (-9940829423/10000000000) (imul_py (-9946461197/10000000000) (-1989264153/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2745671/5000000000) (2745671/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-490264163/5000000000) := sin_encl2 _ (3323/1024) (iadd (-271562847/2500000000) (-490264163/5000000000) (imul_py (-1033397153/10000000000) (-1033382561/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-10570847/2000000000) (10570847/2000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9951952539/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940829423/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-271562847/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-490264163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6594347449/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-814502411/1250000000) := imul_px (-6594347449/10000000000) (-814502411/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-719770221/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-321358571/5000000000) := imul_px (-719770221/10000000000) (-321358571/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3405652551/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (435497589/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-719770221/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-321358571/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (15455826983114193693/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (15455826983114193693/1024000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1324985/524288) (1333831/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5193/2048) (4423/524288) (by norm_num) hx3
  have hc3r : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4085642267/5000000000) := cos_encl2 _ (5193/2048) (isub (-8267672411/10000000000) (-4085642267/5000000000) (imul_py (-102745309/125000000) (-328773289/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-48047691/10000000000) (48047691/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1152951791/2000000000) := sin_encl2 _ (5193/2048) (iadd (5625871437/10000000000) (1152951791/2000000000) (imul_nn (284760693/500000000) (1423854133/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-69342423/10000000000) (69342423/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8267672411/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4085642267/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5625871437/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1152951791/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2153092337/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4183544947/10000000000) := imul_px (-2153092337/5000000000) (-4183544947/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2880341019/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (75063801/250000000) := imul_nn (2880341019/10000000000) (75063801/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-900532123/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-139912847/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1080285399/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1179917449/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (19503082219402060623/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (19503082219402060623/1024000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (102981/524288) (114107/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (53/256) (5563/524288) (by norm_num) hx4
  have hc4r : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9808265321/10000000000) := cos_encl2 _ (53/256) (isub (4882046581/5000000000) (9808265321/10000000000) (imul_nn (978590379/1000000000) (9786454693/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5452657/2500000000) (5452657/2500000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (67481079/312500000) := sin_encl2 _ (53/256) (iadd (390319777/2000000000) (67481079/312500000) (imul_nn (41108777/200000000) (2055554563/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-20767993/2000000000) (20767993/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4882046581/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9808265321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (390319777/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (67481079/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2097594053/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (172257931/400000000) := imul_nn (2097594053/5000000000) (172257931/400000000) hp4 hc4 (by norm_num)
  have hi4 : (838513551/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (948110653/10000000000) := imul_nn (838513551/10000000000) (948110653/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3294655983/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (90172101/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2999084349/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3307945551/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (45284754542132019879/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (45284754542132019879/2048000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (427575/131072) (430793/131072) hx5r (by norm_num)
  have hd5 := dtrig _ (3353/1024) (1609/131072) (by norm_num) hx5
  have hc5r : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9894918283/10000000000) := cos_encl2 _ (3353/1024) (isub (-4964089411/5000000000) (-9894918283/10000000000) (imul_py (-9911921967/10000000000) (-4955587569/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3251371/2000000000) (3251371/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1202536723/10000000000) := sin_encl2 _ (3353/1024) (iadd (-289197597/2000000000) (-1202536723/10000000000) (imul_py (-662156123/5000000000) (-662106231/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121675739/10000000000) (121675739/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4964089411/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9894918283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-289197597/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1202536723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-954544793/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-371088217/1000000000) := imul_px (-954544793/2500000000) (-371088217/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-556098083/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-450986249/10000000000) := imul_px (-556098083/10000000000) (-450986249/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-523523189/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-10399813/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1221493133/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1428479651/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (50414736185643503577/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (50414736185643503577/2048000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3023575/524288) (3037993/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11839/2048) (7209/524288) (by norm_num) hx6
  have hc6r : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8830394189/10000000000) := cos_encl2 _ (11839/2048) (isub (8697138421/10000000000) (8830394189/10000000000) (imul_nn (1752670411/2000000000) (1752836111/2000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-33106817/5000000000) (33106817/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46945469/100000000) := sin_encl2 _ (11839/2048) (iadd (-4936018427/10000000000) (-46945469/100000000) (imul_py (-192620411/400000000) (-1203763763/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-15063519/1250000000) (15063519/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8697138421/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8830394189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4936018427/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-46945469/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (364838173/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (304756523/1000000000) := imul_nn (364838173/1250000000) (304756523/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1703529629/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-315092129/2000000000) := imul_px (-1703529629/10000000000) (-315092129/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (479036439/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (29435671/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (739456637/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1281498657/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (54752073863943061923/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (54752073863943061923/2048000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (419769/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1655/1024) (3911/262144) (by norm_num) hx7
  have hc7r : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-152450251/5000000000) := cos_encl2 _ (1655/1024) (isub (-120605799/2000000000) (-152450251/5000000000) (imul_py (-113497503/2500000000) (-90787897/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-149038983/10000000000) (149038983/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9996462543/10000000000) := sin_encl2 _ (1655/1024) (iadd (4990902177/5000000000) (9996462543/10000000000) (imul_nn (9988577559/10000000000) (4994844669/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1354641/2000000000) (1354641/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-120605799/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-152450251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4990902177/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9996462543/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-189915961/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-46574301/5000000000) := imul_px (-189915961/10000000000) (-46574301/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3049490321/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (31482529/100000000) := imul_nn (3049490321/10000000000) (31482529/100000000) hp7 hs7 (by norm_num)
  have hS7 : (1102633117/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1425209249/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1894473479/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4429751557/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (58509246658219237437/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (58509246658219237437/2048000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1801571/524288) (1818269/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3535/1024) (8349/524288) (by norm_num) hx8
  have hc8r : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-591985517/625000000) := cos_encl2 _ (3535/1024) (isub (-9570301963/10000000000) (-591985517/625000000) (imul_py (-4760819381/5000000000) (-9520431473/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48663201/10000000000) (48663201/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-580772889/2000000000) := sin_encl2 _ (3535/1024) (iadd (-1603752853/5000000000) (-580772889/2000000000) (imul_py (-305587881/1000000000) (-3055491341/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-9476681/625000000) (9476681/625000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9570301963/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-591985517/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1603752853/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-580772889/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2784300813/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-333442091/1250000000) := imul_px (-2784300813/10000000000) (-333442091/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-933163947/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-817816149/10000000000) := imul_px (-933163947/10000000000) (-817816149/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-579034579/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (18288177/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2855783011/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (225745963/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (15455826983120721477/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (15455826983120721477/512000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5299941/1048576) (5335323/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5193/1024) (17691/1048576) (by norm_num) hx9
  have hc9r : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (917602693/2500000000) := cos_encl2 _ (5193/1024) (isub (3353981541/10000000000) (917602693/2500000000) (imul_nn (702389241/2000000000) (878111527/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-19745583/1250000000) (19745583/1250000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651122343/5000000000) := sin_encl2 _ (5193/1024) (iadd (-942209737/1000000000) (-4651122343/5000000000) (imul_py (-4681418651/5000000000) (-4680752377/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14815017/2500000000) (14815017/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3353981541/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (917602693/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-942209737/1000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651122343/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (439581031/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (248927797/2500000000) := imul_nn (439581031/5000000000) (248927797/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2556032103/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2438349921/10000000000) := imul_px (-2556032103/10000000000) (-2438349921/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (300127483/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (589296479/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (74937727/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1173585487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (6478783676154713607/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (6478783676154713607/204800000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (114691/524288) (133117/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (121/512) (9213/524288) (by norm_num) hx10
  have hc10r : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9763185433/10000000000) := cos_encl2 _ (121/512) (isub (4839699159/5000000000) (9763185433/10000000000) (imul_nn (9720541359/10000000000) (1215255299/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-41143041/10000000000) (41143041/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2512183651/10000000000) := sin_encl2 _ (121/512) (iadd (135633929/625000000) (2512183651/10000000000) (imul_nn (2340982511/10000000000) (585336001/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-170839647/10000000000) (170839647/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4839699159/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9763185433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (135633929/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2512183651/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2379431097/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1243975413/5000000000) := imul_nn (2379431097/10000000000) (1243975413/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (533473801/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (320089659/5000000000) := imul_nn (533473801/10000000000) (320089659/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (133977929/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (458317973/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (833224709/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (362752961/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (33734789645350700229/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (33734789645350700229/1024000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (801217/524288) (820287/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3167/2048) (9535/524288) (by norm_num) hx11
  have hc11r : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (425883357/10000000000) := cos_encl2 _ (3167/2048) (isub (31109981/5000000000) (425883357/10000000000) (imul_nn (244031477/10000000000) (122035921/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-36362303/2000000000) (36362303/2000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000729917/5000000000) := sin_encl2 _ (3167/2048) (iadd (9990928909/10000000000) (5000729917/5000000000) (imul_nn (9995367739/10000000000) (2499255251/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-443883/1000000000) (443883/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (31109981/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (425883357/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9990928909/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5000729917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (14432141/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (25639177/2500000000) := imul_nn (14432141/10000000000) (25639177/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2317431541/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (301055669/1250000000) := imul_nn (2317431541/10000000000) (301055669/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2693990721/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (942275123/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (100821/320000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4222210157/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp67 rp68 h1 h2
  have hx12r : (69917818405058591631/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (69917818405058591631/2048000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (713983/262144) (723969/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5617/2048) (4993/262144) (by norm_num) hx12
  have hc12r : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9139169347/10000000000) := cos_encl2 _ (5617/2048) (isub (-1857760809/2000000000) (-9139169347/10000000000) (imul_py (-1842964487/2000000000) (-9213150957/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-7398161/1000000000) (7398161/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4059717603/10000000000) := sin_encl2 _ (5617/2048) (iadd (370798759/1000000000) (4059717603/10000000000) (imul_nn (1941750159/5000000000) (31073639/80000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-21939091/1250000000) (21939091/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1857760809/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9139169347/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (370798759/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4059717603/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1062102131/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1005195181/5000000000) := imul_px (-1062102131/5000000000) (-1005195181/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (815665213/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (464196973/5000000000) := imul_nn (815665213/10000000000) (464196973/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (569786459/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (175871013/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3966321463/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5150604103/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-714475991/10000000000) (-44514567/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (54492376467/10000000000) (17710231491/2500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3186306393/1250000000) (-3015585543/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7071862333/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (9298733757/2000000000) := iadd (7071862333/2500000000) (9298733757/2000000000) (iadd (13444475119/2500000000) (70618353129/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3914082421/5000000000) (24189134249/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2092432917/10000000000) (-1549344321/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2446995639/2500000000) (1392590919/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-1763218189/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (1649358461/1000000000) := isub (-1763218189/10000000000) (1649358461/1000000000) (isub (9377509163/10000000000) (13140783583/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (157061747/2000000000) (431478991/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (1400779547/1250000000) (12769043297/10000000000) hT hi12 (by norm_num)
  have hY := iadd (11991545111/10000000000) (13632001279/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7304026569/2500000000) (-27620289851/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-377160041/10000000000) (-318619223/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-28897487053/10000000000) (-2724312981/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-473543739319/2500000000) (-377971443653/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25760192871/10000000000) (15043334961/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (75987014743/2000000000) (201180725861/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (52529233/250000000) (1396614111/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (76407248607/2000000000) (50644334993/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-399438953/625000000) (-5178804347/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-1758540563/100000000) (-154149079047/10000000000) hw hi12 (by norm_num)
  have hZI := isub (147758055799/10000000000) (170675251953/10000000000) g3 g4 (by norm_num)
  have hPR2 : (24124478157/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (43311470397/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (515377773/400000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (32127572943/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24124478157/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (515377773/400000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (39/64) (3521/256) (3836687/16777216) (24124478157/10000000000) (515377773/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14053/1024) ≤ t) (h4 : t ≤ (3521/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14053/1024) ≤ t ∧ t ≤ (3521/256) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp75 rp76 h1 h2
  have hx2r : (4870398664197911871/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1220285611377348257/128000000000000000) := imul_nn (4870398664197911871/512000000000000000) (1220285611377348257/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (423257/131072) (426023/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6635/2048) (1383/131072) (by norm_num) hx2
  have hc2r : (-1992441633/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9940974191/10000000000) := cos_encl2 _ (6635/2048) (isub (-1992441633/2000000000) (-9940974191/10000000000) (imul_py (-2487967043/2500000000) (-1243914273/1250000000) pt107.1 hd2.1 (by norm_num)) (imul_nx (-10339993/10000000000) (10339993/10000000000) pt107.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-542482897/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-87489791/1000000000) := sin_encl2 _ (6635/2048) (iadd (-542482897/5000000000) (-87489791/1000000000) (imul_py (-122494891/1250000000) (-15311009/156250000) pt107.2 hd2.1 (by norm_num)) (imul_nx (-52503333/5000000000) (52503333/5000000000) pt107.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992441633/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9940974191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-542482897/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-87489791/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1306007121/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6445922693/10000000000) := imul_px (-1306007121/2000000000) (-6445922693/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-142234837/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-567300969/10000000000) := imul_px (-142234837/2000000000) (-567300969/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (693992879/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3554077307/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-142234837/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-567300969/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp77 rp78 h1 h2
  have hx3r : (7719399246319926217/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3868213868403545479/256000000000000000) := imul_nn (7719399246319926217/512000000000000000) (3868213868403545479/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2632533/1048576) (2667691/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (647/256) (17579/1048576) (by norm_num) hx3
  have hc3r : (-826868783/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-252321723/312500000) := cos_encl2 _ (647/256) (isub (-826868783/1000000000) (-252321723/312500000) (imul_py (-102150821/125000000) (-4085458643/5000000000) pt108.1 hd3.1 (by norm_num)) (imul_px (-1932443/200000000) (1932443/200000000) pt108.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (225025487/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2950225293/5000000000) := sin_encl2 _ (647/256) (iadd (225025487/400000000) (2950225293/5000000000) (imul_nn (5762638921/10000000000) (144086221/250000000) pt108.2 hd3.1 (by norm_num)) (imul_nx (-68500873/5000000000) (68500873/5000000000) pt108.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-826868783/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-252321723/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (225025487/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2950225293/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4233416079/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2031765993/5000000000) := imul_px (-4233416079/10000000000) (-2031765993/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (353900189/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (302092217/1000000000) := imul_nn (353900189/1250000000) (302092217/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-190862921/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-509454679/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2120027327/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2453621201/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp79 rp80 h1 h2
  have hx4r : (9740797328402358387/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (244057122275313319/12800000000000000) := imul_nn (9740797328402358387/512000000000000000) (244057122275313319/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (45919/262144) (56993/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (201/1024) (5537/262144) (by norm_num) hx4
  have hc4r : (976458851/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924582591/5000000000) := cos_encl2 _ (201/1024) (isub (976458851/1000000000) (4924582591/5000000000) (imul_nn (4902891459/5000000000) (4903985387/5000000000) pt109.1 hd4.1 (by norm_num)) (imul_px (-5149301/1250000000) (5149301/1250000000) pt109.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (108919453/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (431494761/2000000000) := sin_encl2 _ (201/1024) (iadd (108919453/625000000) (431494761/2000000000) (imul_nn (1949874999/10000000000) (975155027/5000000000) pt109.2 hd4.1 (by norm_num)) (imul_px (-207163751/10000000000) (207163751/10000000000) pt109.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (976458851/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924582591/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (108919453/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (431494761/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2052751171/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (528967829/1250000000) := imul_nn (2052751171/5000000000) (528967829/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (732719571/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (926969313/10000000000) := imul_nn (732719571/10000000000) (926969313/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1671025329/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3722287953/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1426373449/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1690295257/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (22617430983423295851/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (566683088968359979/25600000000000000) := imul_nn (22617430983423295851/1024000000000000000) (566683088968359979/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3395055/1048576) (3446289/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6681/2048) (25617/1048576) (by norm_num) hx5
  have hc5r : (-9956744031/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-309218483/312500000) := cos_encl2 _ (6681/2048) (isub (-9956744031/10000000000) (-309218483/312500000) (imul_py (-9927349/10000000) (-9924386487/10000000000) pt110.1 hd5.1 (by norm_num)) (imul_nx (-29395031/10000000000) (29395031/10000000000) pt110.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-361437327/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-96033451/1000000000) := sin_encl2 _ (6681/2048) (iadd (-361437327/2500000000) (-96033451/1000000000) (imul_py (-601610721/5000000000) (-150357797/1250000000) pt110.2 hd5.1 (by norm_num)) (imul_nx (-121263933/5000000000) (121263933/5000000000) pt110.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956744031/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-309218483/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-361437327/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-96033451/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-466758949/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3618753553/10000000000) := imul_px (-466758949/1250000000) (-3618753553/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-271099237/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-35120939/1000000000) := imul_px (-271099237/5000000000) (-35120939/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-196010467/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (64709/6250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (288818553/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (757345281/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp83 rp84 h1 h2
  have hx6r : (25179595821048731413/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1261757018231023069/51200000000000000) := imul_nn (25179595821048731413/1024000000000000000) (1261757018231023069/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6018711/1048576) (6075753/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11811/2048) (28521/1048576) (by norm_num) hx6
  have hc6r : (4280040837/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4415876961/5000000000) := cos_encl2 _ (11811/2048) (isub (4280040837/5000000000) (4415876961/5000000000) (imul_nn (8694309133/10000000000) (8697526463/10000000000) pt111.1 hd6.1 (by norm_num)) (imul_nx (-134227459/10000000000) (134227459/10000000000) pt111.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-323215611/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469648329/1000000000) := sin_encl2 _ (11811/2048) (iadd (-323215611/625000000) (-469648329/1000000000) (imul_py (-616859909/1250000000) (-2466526897/5000000000) pt111.2 hd6.1 (by norm_num)) (imul_px (-29571313/1250000000) (29571313/1250000000) pt111.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4280040837/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4415876961/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-323215611/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469648329/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (69835007/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2963884139/10000000000) := imul_nn (69835007/250000000) (2963884139/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1735507817/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-766298631/5000000000) := imul_px (-1735507817/10000000000) (-766298631/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1200689673/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3067418539/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (575040607/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (748391931/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp85 rp86 h1 h2
  have hx7r : (27345875324661188087/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1712887408706723571/64000000000000000) := imul_nn (27345875324661188087/1024000000000000000) (1712887408706723571/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (412089/262144) (427591/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (205/128) (7751/262144) (by norm_num) hx7
  have hc7r : (-603150457/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373171/312500000) := cos_encl2 _ (205/128) (isub (-603150457/10000000000) (-373171/312500000) (imul_py (-153806599/5000000000) (-307478731/10000000000) pt112.1 hd7.1 (by norm_num)) (imul_px (-295537259/10000000000) (295537259/10000000000) pt112.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9981802983/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (39079543/39062500) := sin_encl2 _ (205/128) (iadd (9981802983/10000000000) (39079543/39062500) (imul_nn (2497724601/2500000000) (9995267587/10000000000) pt112.2 hd7.1 (by norm_num)) (imul_nx (-9095421/10000000000) (9095421/10000000000) pt112.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-603150457/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-373171/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9981802983/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (39079543/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-184265611/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-141557/400000000) := imul_px (-184265611/10000000000) (-141557/400000000) hp7 hc7 (by norm_num)
  have hi7 : (2958165643/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3056385083/10000000000) := imul_nn (2958165643/10000000000) (3056385083/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (443422747/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1531939807/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (565313/1600000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (910633789/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp87 rp88 h1 h2
  have hx8r : (29222391985213595753/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7321713668257839767/256000000000000000) := imul_nn (29222391985213595753/1024000000000000000) (7321713668257839767/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (892433/262144) (909039/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7037/2048) (8303/262144) (by norm_num) hx8
  have hc8r : (-4830779563/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472922319/10000000000) := cos_encl2 _ (7037/2048) (isub (-4830779563/5000000000) (-9472922319/10000000000) (imul_py (-2392410201/2500000000) (-9564840641/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-45959161/5000000000) (45959161/5000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1602583633/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-324688107/1250000000) := sin_encl2 _ (7037/2048) (iadd (-1602583633/5000000000) (-324688107/1250000000) (imul_py (-90689497/312500000) (-1450304109/5000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-151551681/5000000000) (151551681/5000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4830779563/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9472922319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1602583633/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-324688107/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2720990459/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2582572097/10000000000) := imul_px (-2720990459/10000000000) (-2582572097/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-902673103/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-354074663/5000000000) := imul_px (-902673103/10000000000) (-354074663/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-125969181/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (481307517/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2630533147/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3845019619/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (7719399246323186513/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7736427736803967831/256000000000000000) := imul_nn (7719399246323186513/256000000000000000) (7736427736803967831/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5264599/1048576) (5334825/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10351/2048) (35113/1048576) (by norm_num) hx9
  have hc9r : (3034560623/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (916855791/2500000000) := cos_encl2 _ (10351/2048) (isub (3034560623/10000000000) (916855791/2500000000) (imul_nn (418756529/1250000000) (670386311/2000000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-315491609/10000000000) (315491609/10000000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9533738309/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4651983979/5000000000) := sin_encl2 _ (10351/2048) (iadd (-9533738309/10000000000) (-4651983979/5000000000) (imul_py (-9421494301/10000000000) (-4708105983/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-14030501/1250000000) (14030501/1250000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3034560623/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (916855791/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9533738309/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4651983979/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (768588763/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (961324009/10000000000) := imul_nn (768588763/10000000000) (961324009/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-499806601/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-589123609/2500000000) := imul_px (-499806601/2000000000) (-589123609/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (264712039/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (721315763/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (65750071/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1488525183/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp91 rp92 h1 h2
  have hx10r : (3235822831183217483/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4053701056217588349/128000000000000000) := imul_nn (3235822831183217483/102400000000000000) (4053701056217588349/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (48203/262144) (66485/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (7/32) (9141/262144) (by norm_num) hx10
  have hc10r : (484004421/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9837366301/10000000000) := cos_encl2 _ (7/32) (isub (484004421/500000000) (9837366301/10000000000) (imul_nn (4877879991/5000000000) (9761694739/10000000000) pt115.1 hd10.1 (by norm_num)) (imul_px (-37835781/5000000000) (37835781/5000000000) pt115.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457096183/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2510487549/10000000000) := sin_encl2 _ (7/32) (iadd (457096183/2500000000) (2510487549/10000000000) (imul_nn (216877647/1000000000) (2170095811/10000000000) pt115.2 hd10.1 (by norm_num)) (imul_px (-170195869/5000000000) (170195869/5000000000) pt115.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (484004421/500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9837366301/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457096183/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2510487549/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (286938631/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (483653279/2000000000) := imul_nn (286938631/1250000000) (483653279/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (433578033/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (38571221/625000000) := imul_nn (433578033/10000000000) (38571221/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2560221087/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3860897921/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (22603127/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2105664719/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp93 rp94 h1 h2
  have hx11r : (16848811134311170001/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8442989255526205023/256000000000000000) := imul_nn (16848811134311170001/512000000000000000) (8442989255526205023/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (782187/524288) (820373/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1565/1024) (19093/524288) (by norm_num) hx11
  have hc11r : (242037/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (788474033/10000000000) := cos_encl2 _ (1565/1024) (isub (242037/40000000) (788474033/10000000000) (imul_nn (212175427/5000000000) (424632429/10000000000) pt116.1 hd11.1 (by norm_num)) (imul_px (-90960401/2500000000) (90960401/2500000000) pt116.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984445721/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10006444141/10000000000) := sin_encl2 _ (1565/1024) (iadd (4984445721/5000000000) (10006444141/10000000000) (imul_nn (1996871057/2000000000) (4995490149/5000000000) pt116.2 hd11.1 (by norm_num)) (imul_px (-15463843/10000000000) (15463843/10000000000) pt116.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (242037/40000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (788474033/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984445721/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10006444141/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (13519201/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (36577919/2000000000) := imul_nn (13519201/10000000000) (36577919/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (556821701/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2321033337/10000000000) := imul_nn (556821701/2500000000) (2321033337/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (10053673/39062500) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1010946879/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2792364979/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (553337257/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp95 rp96 h1 h2
  have hx12r : (34920393149457596339/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8749356313906692253/256000000000000000) := imul_nn (34920393149457596339/1024000000000000000) (8749356313906692253/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (352061/131072) (361923/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (2789/1024) (4931/131072) (by norm_num) hx12
  have hc12r : (-1161486241/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8980021413/10000000000) := cos_encl2 _ (2789/1024) (isub (-1161486241/1250000000) (-8980021413/10000000000) (imul_py (-9139189357/10000000000) (-142698781/156250000) pt117.1 hd12.1 (by norm_num)) (imul_px (-152700571/10000000000) (152700571/10000000000) pt117.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (928068493/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4402788873/10000000000) := sin_encl2 _ (2789/1024) (iadd (928068493/2500000000) (4402788873/10000000000) (imul_nn (1014023813/2500000000) (4058967593/10000000000) pt117.2 hd12.1 (by norm_num)) (imul_nx (-2148883/62500000) (2148883/62500000) pt117.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1161486241/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8980021413/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (928068493/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4402788873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2043987869/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1900153847/10000000000) := imul_px (-2043987869/10000000000) (-1900153847/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (98188681/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (968505559/10000000000) := imul_nn (98188681/1250000000) (968505559/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (529752419/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2143633669/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3577874427/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1079040723/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (36045233320393797747/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (903118668762521603/25600000000000000) := imul_nn (36045233320393797747/1024000000000000000) (903118668762521603/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3968159/1048576) (4049761/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3915/1024) (40801/1048576) (by norm_num) hx13
  have hc13r : (-400525601/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7514298317/10000000000) := cos_encl2 _ (3915/1024) (isub (-400525601/500000000) (-7514298317/10000000000) (imul_py (-388267223/500000000) (-7759465877/10000000000) pt118.1 hd13.1 (by norm_num)) (imul_nx (-6129189/250000000) (6129189/250000000) pt118.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6602904283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2996910943/5000000000) := sin_encl2 _ (3915/1024) (iadd (-6602904283/10000000000) (-2996910943/5000000000) (imul_py (-3150374003/5000000000) (-6295978163/10000000000) pt118.2 hd13.1 (by norm_num)) (imul_nx (-302156277/10000000000) (302156277/10000000000) pt118.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-400525601/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7514298317/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6602904283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2996910943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1678229603/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-756211877/5000000000) := imul_px (-1678229603/10000000000) (-756211877/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1383330979/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1206393227/10000000000) := imul_px (-1383330979/10000000000) (-1206393227/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-4486239/39062500) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (126241983/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (274317931/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1047202597/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp122 rp123 h1 h2
  have hx14r : (463583408163375487/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1161515107197308899/32000000000000000) := imul_nn (463583408163375487/12800000000000000) (1161515107197308899/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1258603/262144) (1279637/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (9915/2048) (10517/262144) (by norm_num) hx14
  have hc14r : (886730959/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (84174517/500000000) := cos_encl2 _ (9915/2048) (isub (886730959/10000000000) (84174517/500000000) (imul_nn (1284593329/10000000000) (128562797/1000000000) pt121.1 hd14.1 (by norm_num)) (imul_nx (-39786237/1000000000) (39786237/1000000000) pt121.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9968592029/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971490883/2000000000) := sin_encl2 _ (9915/2048) (iadd (-9968592029/10000000000) (-1971490883/2000000000) (imul_py (-99170137/100000000) (-1238629093/1250000000) pt121.2 hd14.1 (by norm_num)) (imul_px (-51578329/10000000000) (51578329/10000000000) pt121.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (886730959/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (84174517/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9968592029/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1971490883/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (8519841/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (337123607/10000000000) := imul_nn (8519841/500000000) (337123607/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1996238181/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-473559333/2500000000) := imul_px (-1996238181/10000000000) (-473559333/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-244520091/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (484166761/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (198305267/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2240794/9765625) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-378255283/10000000000) (382062643/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (2721468669/10000000000) (3944917837/1250000000) hT hI14 (by norm_num)
  have e3 := icmul (59638887/250000000) (2359865249/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2364384433/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (36661135837/10000000000) := iadd (2364384433/5000000000) (36661135837/10000000000) (iadd (1171606693/5000000000) (31941405339/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-420388301/312500000) (13318368481/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1120397/12500000) (-2974579/400000000) hM hI14 (by norm_num)
  have f3 := icmul (-13973667267/5000000000) (-3314915331/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (13141261491/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8432404123/2000000000) := isub (13141261491/10000000000) (8432404123/2000000000) (isub (-13378061157/10000000000) (14214686081/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-131688909/10000000000) (-63898807/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-5491214559/2000000000) (-6498954401/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-3448470213/1250000000) (-26059716411/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (233846339/1000000000) (2318383243/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (710338999/10000000000) (38989027/500000000) hM hi14 (by norm_num)
  have hYI := isub (31173657/200000000) (3926427487/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-473535194397/2500000000) (-1885666131973/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30020446777/10000000000) (3521/1024) hT h2s (by norm_num)
  have g1 := imul_py (-63855957111/10000000000) (-16065575623/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-6864018199/10000000000) (-56865851/100000000) hwi hi14 (by norm_num)
  have hZ := iadd (-7071997531/1000000000) (-18908868173/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (255769433/5000000000) (579595811/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (357189918287/10000000000) (189057807021/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-47200509397/1250000000) (-71206145333/2000000000) g3 g4 (by norm_num)
  have hPR2 : (17337674837/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (12557477779/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4465202221/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (1570537947/400000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17337674837/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4465202221/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (39/64) (5/8) (3521/256) (839921/4194304) (17337674837/10000000000) (4465202221/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_G4x_c27
end EM

#print axioms EM.RB2_G4x_c27.tile0
#print axioms EM.RB2_G4x_c27.tile1
#print axioms EM.RB2_G4x_c27.tile2
#print axioms EM.RB2_G4x_c27.tile3
#print axioms EM.RB2_G4x_c27.tile4
#print axioms EM.RB2_G4x_c27.tile5
