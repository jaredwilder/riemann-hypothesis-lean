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
namespace RB2_G4x_c28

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

theorem logb18 : (361296469736903/125000000000000) ≤ Real.log (((18:ℕ)):ℝ) ∧ Real.log (((18:ℕ)):ℝ) ≤ (144518587894853/50000000000000) :=
  log_next 17 (by norm_num) 40 (708303336013819/250000000000000) (2833213344057111/1000000000000000) (361296469736903/125000000000000) (144518587894853/50000000000000) logb17.1 logb17.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9935342131/10000000000) ≤ Real.cos (6667/2048) ∧ Real.cos (6667/2048) ≤ (-993534213/1000000000)) ∧ ((-14191639/125000000) ≤ Real.sin (6667/2048) ∧ Real.sin (6667/2048) ≤ (-1135331119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1039130063/1250000000) ≤ Real.cos (5227/2048) ∧ Real.cos (5227/2048) ≤ (-8313040503/10000000000)) ∧ ((5558179341/10000000000) ≤ Real.sin (5227/2048) ∧ Real.sin (5227/2048) ≤ (2779089671/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1948228443/2000000000) ≤ Real.cos (467/2048) ∧ Real.cos (467/2048) ≤ (1217642777/1250000000)) ∧ ((2260563721/10000000000) ≤ Real.sin (467/2048) ∧ Real.sin (467/2048) ≤ (1130281861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((8890327551/10000000000) ≤ Real.cos (5947/1024) ∧ Real.cos (5947/1024) ≤ (17363921/19531250)) ∧ ((-4578435981/10000000000) ≤ Real.sin (5947/1024) ∧ Real.sin (5947/1024) ≤ (-228921799/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-588844327/625000000) ≤ Real.cos (3567/1024) ∧ Real.cos (3567/1024) ≤ (-9421509231/10000000000)) ∧ ((-3351889587/10000000000) ≤ Real.sin (3567/1024) ∧ Real.sin (3567/1024) ≤ (-1675944793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3821328481/10000000000) ≤ Real.cos (5227/1024) ∧ Real.cos (5227/1024) ≤ (1910664241/5000000000)) ∧ ((-9241073999/10000000000) ≤ Real.sin (5227/1024) ∧ Real.sin (5227/1024) ≤ (-4620536999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9635047287/10000000000) ≤ Real.cos (555/2048) ∧ Real.cos (555/2048) ≤ (1204380911/1250000000)) ∧ ((2676913103/10000000000) ≤ Real.sin (555/2048) ∧ Real.sin (555/2048) ≤ (167307069/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2338578209/2500000000) ≤ Real.cos (2847/1024) ∧ Real.cos (2847/1024) ≤ (-1870862567/2000000000)) ∧ ((707017153/2000000000) ≤ Real.sin (2847/1024) ∧ Real.sin (2847/1024) ≤ (1767542883/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((469638479/2500000000) ≤ Real.cos (5019/1024) ∧ Real.cos (5019/1024) ≤ (1878553917/10000000000)) ∧ ((-2455491743/2500000000) ≤ Real.sin (5019/1024) ∧ Real.sin (5019/1024) ≤ (-9821966971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9080836737/10000000000) ≤ Real.cos (11983/2048) ∧ Real.cos (11983/2048) ≤ (4540418369/5000000000)) ∧ ((-261742987/625000000) ≤ Real.sin (11983/2048) ∧ Real.sin (11983/2048) ≤ (-4187887791/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8980119699/10000000000) ≤ Real.cos (933/2048) ∧ Real.cos (933/2048) ≤ (89801197/100000000)) ∧ ((4399710239/10000000000) ≤ Real.sin (933/2048) ∧ Real.sin (933/2048) ≤ (27498189/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((1385416711/5000000000) ≤ Real.cos (1321/1024) ∧ Real.cos (1321/1024) ≤ (2770833423/10000000000)) ∧ ((1921691777/2000000000) ≤ Real.sin (1321/1024) ∧ Real.sin (1321/1024) ≤ (4804229443/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 33 64 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 32 64 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4845632613/10000000000) ≤ Real.cos (4253/2048) ∧ Real.cos (4253/2048) ≤ (-1211408153/2500000000)) ∧ ((273361319/312500000) ≤ Real.sin (4253/2048) ∧ Real.sin (4253/2048) ≤ (8747562209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 33 64 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 32 64 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-118623253/125000000) ≤ Real.cos (5777/2048) ∧ Real.cos (5777/2048) ≤ (-9489860239/10000000000)) ∧ ((3153181351/10000000000) ≤ Real.sin (5777/2048) ∧ Real.sin (5777/2048) ≤ (394147669/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 33 64 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 32 64 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8404165167/10000000000) ≤ Real.cos (5261/2048) ∧ Real.cos (5261/2048) ≤ (-4202082583/5000000000)) ∧ ((5419410287/10000000000) ≤ Real.sin (5261/2048) ∧ Real.sin (5261/2048) ≤ (338713143/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((193830713/200000000) ≤ Real.cos (255/1024) ∧ Real.cos (255/1024) ≤ (9691535651/10000000000)) ∧ ((1232288189/5000000000) ≤ Real.sin (255/1024) ∧ Real.sin (255/1024) ≤ (2464576379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9835470391/10000000000) ≤ Real.cos (3403/1024) ∧ Real.cos (3403/1024) ≤ (-983547039/1000000000)) ∧ ((-1806522127/10000000000) ≤ Real.sin (3403/1024) ∧ Real.sin (3403/1024) ≤ (-903261063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((2253045051/2500000000) ≤ Real.cos (5975/1024) ∧ Real.cos (5975/1024) ≤ (1802436041/2000000000)) ∧ ((-4333659881/10000000000) ≤ Real.sin (5975/1024) ∧ Real.sin (5975/1024) ≤ (-108341497/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-521532849/5000000000) ≤ Real.cos (3431/2048) ∧ Real.cos (3431/2048) ≤ (-1043065697/10000000000)) ∧ ((4972725961/5000000000) ≤ Real.sin (3431/2048) ∧ Real.sin (3431/2048) ≤ (9945451923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-1862079809/2000000000) ≤ Real.cos (7199/2048) ∧ Real.cos (7199/2048) ≤ (-2327599761/2500000000)) ∧ ((-3649173829/10000000000) ≤ Real.sin (7199/2048) ∧ Real.sin (7199/2048) ≤ (-912293457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((1031499607/2500000000) ≤ Real.cos (5261/1024) ∧ Real.cos (5261/1024) ≤ (4125998429/10000000000)) ∧ ((-1138640479/1250000000) ≤ Real.sin (5261/1024) ∧ Real.sin (5261/1024) ≤ (-9109123831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1192059161/1250000000) ≤ Real.cos (313/1024) ∧ Real.cos (313/1024) ≤ (9536473289/10000000000)) ∧ ((3009265229/10000000000) ≤ Real.sin (313/1024) ∧ Real.sin (313/1024) ≤ (300926523/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-48325469/1000000000) ≤ Real.cos (829/512) ∧ Real.cos (829/512) ≤ (-483254689/10000000000)) ∧ ((9988316419/10000000000) ≤ Real.sin (829/512) ∧ Real.sin (829/512) ≤ (499415821/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-7117446669/10000000000) ≤ Real.cos (8029/2048) ∧ Real.cos (8029/2048) ≤ (-1779361667/2500000000)) ∧ ((-878047843/1250000000) ≤ Real.sin (8029/2048) ∧ Real.sin (8029/2048) ≤ (-7024382743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((113510281/500000000) ≤ Real.cos (1265/256) ∧ Real.cos (1265/256) ≤ (2270205621/10000000000)) ∧ ((-9738899653/10000000000) ≤ Real.sin (1265/256) ∧ Real.sin (1265/256) ≤ (-2434724913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((9243057787/10000000000) ≤ Real.cos (6033/1024) ∧ Real.cos (6033/1024) ≤ (2310764447/2500000000)) ∧ ((-477065947/1250000000) ≤ Real.sin (6033/1024) ∧ Real.sin (6033/1024) ≤ (-152661103/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 34 64 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 33 64 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7029699649/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1736316061/2500000000) := imul_px (-7029699649/10000000000) (-1736316061/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-84086933/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-47280129/625000000) := imul_px (-84086933/1000000000) (-47280129/625000000) hp2 hs2 (by norm_num)
  have hS2 : (2970300351/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (763683939/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-84086933/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-47280129/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-965304149/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4691159423/10000000000) := imul_px (-965304149/2000000000) (-4691159423/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (778654621/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3249374411/10000000000) := imul_nn (778654621/2500000000) (3249374411/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-928110197/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1636423667/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1136874577/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2492892347/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2377092401/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4882579233/10000000000) := imul_nn (2377092401/5000000000) (4882579233/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (13192103/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (591011057/5000000000) := imul_nn (13192103/125000000) (591011057/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (362245551/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1623077783/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1664558697/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3674914461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4425602391/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2149264707/5000000000) := imul_px (-4425602391/10000000000) (-2149264707/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-754737861/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-629740897/10000000000) := imul_px (-754737861/10000000000) (-629740897/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1527637983/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-131546731/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2574379533/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (761293391/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt12.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (350413039/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1827482581/5000000000) := imul_nn (350413039/1000000000) (1827482581/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-479665113/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22115147/125000000) := imul_px (-479665113/2500000000) (-22115147/125000000) hp6 hs6 (by norm_num)
  have hS6 : (1976492407/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1301295657/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (655719081/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (318990451/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-340022003/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-221043797/10000000000) := imul_px (-340022003/10000000000) (-221043797/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (228224351/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3773187997/10000000000) := imul_nn (228224351/625000000) (3773187997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (409117601/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2381547517/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4307308697/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5049149801/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3349715637/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-801501119/2500000000) := imul_px (-3349715637/10000000000) (-801501119/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-309414067/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-137017509/1250000000) := imul_px (-309414067/2500000000) (-137017509/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1713245233/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-824456959/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3069652429/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3953009729/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (236112287/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (662788261/5000000000) := imul_nn (236112287/2000000000) (662788261/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3101779477/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1477639919/5000000000) := imul_px (-3101779477/10000000000) (-1477639919/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-266341899/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (501119563/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4015881/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (997729891/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2924475971/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1530832731/5000000000) := imul_nn (2924475971/10000000000) (1530832731/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (382553123/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (179952983/2000000000) := imul_nn (382553123/5000000000) (179952983/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2391792173/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (142511401/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (366489599/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (948747403/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-18094019/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (19784011/10000000000) := imul_px (-18094019/2000000000) (19784011/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1451463529/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (150777687/500000000) := imul_nn (1451463529/5000000000) (150777687/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1150661039/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (895642259/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (227244141/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2456524273/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2719779687/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2578368037/10000000000) := imul_px (-2719779687/10000000000) (-2578368037/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (46600889/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (21437627/200000000) := imul_nn (46600889/500000000) (21437627/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-418457609/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1004200999/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1141981009/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (748116237/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7232900693108306357/204800000000000000) := imul_nn (9031186687618769079/256000000000000000) (7232900693108306357/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (506163/131072) (511309/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7949/2048) (2573/131072) (by norm_num) hx13
  have hc13r : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1450516813/2000000000) := cos_encl2 _ (7949/2048) (isub (-1503733493/2000000000) (-1450516813/2000000000) (imul_py (-3693168677/5000000000) (-28847321/39062500) pt33.1 hd13.1 (by norm_num)) (imul_nx (-132330111/10000000000) (132330111/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6594773841/10000000000) := sin_encl2 _ (7949/2048) (iadd (-6886066681/10000000000) (-6594773841/10000000000) (imul_py (-3370534843/5000000000) (-1684942709/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-28999399/2000000000) (28999399/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1450516813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6594773841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1042652139/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-96624103/500000000) := imul_px (-1042652139/5000000000) (-96624103/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-381970459/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1757205711/10000000000) := imul_px (-381970459/2000000000) (-1757205711/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2503761887/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-928281061/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2658071741/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (845544837/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (116151510719650259/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9302347204730733781/256000000000000000) := imul_nn (116151510719650259/3200000000000000) (9302347204730733781/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5118477/1048576) (5160435/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5019/1024) (20979/1048576) (by norm_num) hx14
  have hc14r : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037531661/5000000000) := cos_encl2 _ (5019/1024) (isub (420417133/2500000000) (1037531661/5000000000) (imul_nn (1878177937/10000000000) (1878553917/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-39301881/2000000000) (39301881/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782416697/10000000000) := sin_encl2 _ (5019/1024) (iadd (-9859551451/10000000000) (-9782416697/10000000000) (imul_py (-2455491743/2500000000) (-1227500147/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37584479/10000000000) (37584479/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1037531661/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9782416697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (107822137/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (5545843/100000000) := imul_nn (107822137/2500000000) (5545843/100000000) hp14 hc14 (by norm_num)
  have hi14 : (-1317538693/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2508844173/10000000000) := imul_px (-1317538693/5000000000) (-2508844173/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2072473339/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-373696761/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4598871/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (429720003/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (9535044758077575191/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298298076644165741/8000000000000000) := imul_nn (9535044758077575191/256000000000000000) (298298076644165741/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6113553/1048576) (6157039/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11983/2048) (21743/1048576) (by norm_num) hx15
  have hc15r : (8992045533/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4583837847/5000000000) := cos_encl2 _ (11983/2048) (isub (8992045533/10000000000) (4583837847/5000000000) (imul_nn (9078884489/10000000000) (4540418369/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-21709739/2500000000) (21709739/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1094046417/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3998689579/10000000000) := sin_encl2 _ (11983/2048) (iadd (-1094046417/2500000000) (-3998689579/10000000000) (imul_py (-261742987/625000000) (-837397491/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-47074469/2500000000) (47074469/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (8992045533/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4583837847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1094046417/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3998689579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1112772077/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (591771257/2500000000) := imul_nn (1112772077/5000000000) (591771257/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-564963461/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-4948407/50000000) := imul_px (-564963461/5000000000) (-4948407/50000000) hp15 hs15 (by norm_num)
  have hS15 : (30614163/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1993388267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1106932567/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (182299653/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (4881142445501481341/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19546057344616205631/512000000000000000) := imul_nn (4881142445501481341/128000000000000000) (19546057344616205631/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (227721/524288) (249975/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (933/2048) (11127/524288) (by norm_num) hx16
  have hc16r : (8884721941/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9073495051/10000000000) := cos_encl2 _ (933/2048) (isub (8884721941/10000000000) (9073495051/10000000000) (imul_nn (2244524323/2500000000) (89801197/100000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-93375351/10000000000) (93375351/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4208133689/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2295147967/5000000000) := sin_encl2 _ (933/2048) (iadd (4208133689/10000000000) (2295147967/5000000000) (imul_nn (4398719383/10000000000) (27498189/62500000) pt42.2 hd16.1 (by norm_num)) (imul_px (-95292847/5000000000) (95292847/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8884721941/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9073495051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4208133689/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2295147967/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2127008517/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (453674969/2000000000) := imul_nn (2127008517/10000000000) (453674969/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1007430087/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1147574531/10000000000) := imul_nn (1007430087/10000000000) (1147574531/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (570019833/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (532720389/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-1243781/125000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1876773143/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (2493936046104656699/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (79893783089066473089/2048000000000000000) := imul_nn (2493936046104656699/64000000000000000) (79893783089066473089/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (665083/524288) (687621/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1321/1024) (11269/524288) (by norm_num) hx17
  have hc17r : (2563670007/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2977356791/10000000000) := cos_encl2 _ (1321/1024) (isub (2563670007/10000000000) (2977356791/10000000000) (imul_nn (22161547/80000000) (2770833423/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-25815421/1250000000) (25815421/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9546683337/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208501867/1250000000) := sin_encl2 _ (1321/1024) (iadd (9546683337/10000000000) (1208501867/1250000000) (imul_nn (9606239387/10000000000) (4804229443/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-1191121/200000000) (1191121/200000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (2563670007/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2977356791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9546683337/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1208501867/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (29742781/500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (361057761/5000000000) := imul_nn (29742781/500000000) (361057761/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (553786001/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2344839447/10000000000) := imul_nn (553786001/2500000000) (2344839447/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (359366869/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2491939317/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (528910381/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (422161259/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (1272124869943635463/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4075279660046959747/102400000000000000) := imul_nn (1272124869943635463/32000000000000000) (4075279660046959747/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2154583/1048576) (2200489/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4253/2048) (22953/1048576) (by norm_num) hx18
  have hc18r : (-5037114009/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4652990303/10000000000) := cos_encl2 _ (4253/2048) (isub (-5037114009/10000000000) (-4652990303/10000000000) (imul_py (-4845632613/10000000000) (-4844471699/10000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-47870349/2500000000) (47870349/2500000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (4319698547/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8853631589/10000000000) := sin_encl2 _ (4253/2048) (iadd (4319698547/5000000000) (8853631589/10000000000) (imul_nn (4372733237/5000000000) (8747562209/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-5303469/500000000) (5303469/500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5037114009/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-4652990303/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (4319698547/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8853631589/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1187259839/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1048291323/10000000000) := imul_px (-1187259839/10000000000) (-1048291323/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (973202653/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1043411087/5000000000) := imul_nn (973202653/5000000000) (1043411087/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1687675113/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3935587311/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (406204683/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1577108691/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (10367369645641721979/256000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10378779346692463483/256000000000000000) := imul_nn (10367369645641721979/256000000000000000) (10378779346692463483/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (2934357/1048576) (2981291/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5777/2048) (23467/1048576) (by norm_num) hx19
  have hc19r : (-4780214023/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2354228973/2500000000) := cos_encl2 _ (5777/2048) (isub (-4780214023/5000000000) (-2354228973/2500000000) (imul_py (-118623253/125000000) (-4743741849/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-35283903/5000000000) (35283903/5000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (2940009813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (84139081/250000000) := sin_encl2 _ (5777/2048) (iadd (2940009813/10000000000) (84139081/250000000) (imul_nn (3152391701/10000000000) (394147669/1250000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-3318467/156250000) (3318467/156250000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4780214023/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2354228973/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (2940009813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (84139081/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2193314143/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2063246257/10000000000) := imul_px (-2193314143/10000000000) (-2063246257/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (128831229/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (772113699/10000000000) := imul_nn (128831229/2000000000) (772113699/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-50563903/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (936170527/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (188248119/400000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (7080548463/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-936170527/10000000000) (50563903/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (64728674511/10000000000) (9749237603/1000000000) hT hI19 (by norm_num)
  have e3 := icmul (-41672968717/10000000000) (-39201678883/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (22119535267/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (29271758331/5000000000) := iadd (22119535267/10000000000) (29271758331/5000000000) (iadd (3987031499/625000000) (19549039109/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6962165531/10000000000) (1031213777/400000000) hT hS19 (by norm_num)
  have f2 := imul_py (-442534279/1250000000) (-1139783533/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (2447793351/2000000000) (14670160281/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-9676379373/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (8540825951/5000000000) := isub (-9676379373/5000000000) (8540825951/5000000000) (isub (-936519693/2000000000) (29320618657/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (199876981/2000000000) (68541067/625000000) hM hr19 (by norm_num)
  have u2 := imul_nn (2214915807/2500000000) (10631266699/10000000000) hT hi19 (by norm_num)
  have hY := iadd (9859048133/10000000000) (11727923771/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30199836679/10000000000) (-28377695589/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-7721137/200000000) (-78003283/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-29887823547/10000000000) (-27991638739/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1898443567753/10000000000) (-1894121246337/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (537853241/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (19540192859/500000000) (83277662537/2000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (66445417/2000000000) hwi hi19 (by norm_num)
  have hZ := iadd (19540192859/500000000) (41672053977/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-943744897/10000000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-29316285709/2000000000) (-6100549201/500000000) hw hi19 (by norm_num)
  have hZI := isub (121067239123/10000000000) (29316285709/2000000000) g3 g4 (by norm_num)
  have hPR2 : (8984812693/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (27720857131/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-965188543/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (32668464679/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8984812693/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (1/2) (33/64) (28199/2048) (15035/65536) (8984812693/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1755249521/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-69736737/100000000) := imul_px (-1755249521/2500000000) (-69736737/100000000) hp2 hc2 (by norm_num)
  have hi2 : (-915591199/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-836295701/10000000000) := imul_px (-915591199/10000000000) (-836295701/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (744750479/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (30263263/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-915591199/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-836295701/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4878368411/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4784513879/10000000000) := imul_px (-4878368411/10000000000) (-4784513879/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (382716887/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3169559597/10000000000) := imul_nn (382716887/1250000000) (3169559597/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-379873299/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1758187579/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2146143897/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (291657987/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (956066467/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4858874833/10000000000) := imul_nn (956066467/2000000000) (4858874833/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1167963357/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1283825059/10000000000) := imul_nn (1167963357/10000000000) (1283825059/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (36012073/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1550343627/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1657053627/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (723417791/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-440856009/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-866676933/2000000000) := imul_px (-440856009/1000000000) (-866676933/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-431179177/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-371984423/5000000000) := imul_px (-431179177/5000000000) (-371984423/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-6110377/40000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1232697411/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (24517489/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2873120109/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3603809629/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3703457527/10000000000) := imul_nn (3603809629/10000000000) (3703457527/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-454909453/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-847362299/5000000000) := imul_px (-454909453/2500000000) (-847362299/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2076215379/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (617690029/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (39506943/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1178395511/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44967507/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-333654557/10000000000) := imul_px (-44967507/1000000000) (-333654557/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3696183459/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (376484267/1000000000) := imul_nn (3696183459/10000000000) (376484267/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1626540309/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2137105559/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4328294547/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4943238181/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-828079463/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3218003407/10000000000) := imul_px (-828079463/2500000000) (-3218003407/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1342719647/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-152191301/1250000000) := imul_px (-1342719647/10000000000) (-152191301/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1685777543/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-135112231/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (29855749/100000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3725707773/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (325427997/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (713111371/5000000000) := imul_nn (325427997/2500000000) (713111371/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3059426473/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-592323799/2000000000) := imul_px (-3059426473/10000000000) (-592323799/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-76813111/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (172662447/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-73851573/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (382044389/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2944961097/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3032507399/10000000000) := imul_nn (2944961097/10000000000) (3032507399/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (882184831/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (502439981/5000000000) := imul_nn (882184831/10000000000) (502439981/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1280447771/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3377832293/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (404166629/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (88448437/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-200962737/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-88748069/10000000000) := imul_px (-200962737/10000000000) (-88748069/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1476287513/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (3014265323/10000000000) := imul_nn (1476287513/5000000000) (3014265323/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (471986561/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (51391941/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (940227071/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4783234063/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1377135493/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2666577711/10000000000) := imul_px (-1377135493/5000000000) (-2666577711/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (33976329/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (48515441/500000000) := imul_nn (33976329/400000000) (48515441/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-394338181/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (622506513/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4610316509/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5753542883/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2011903861/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-948683977/5000000000) := imul_px (-2011903861/10000000000) (-948683977/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1986594397/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-374316331/2000000000) := imul_px (-1986594397/10000000000) (-374316331/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1203121021/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1274861441/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (20497829/78125000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (970490307/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (21725277/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (658907831/10000000000) := imul_nn (21725277/400000000) (658907831/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2614992901/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-126864451/500000000) := imul_px (-2614992901/10000000000) (-126864451/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1863110117/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-61595361/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8729211/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (84042013/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (76364307620854740929/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (29862600459820557/800000000000000) := imul_nn (76364307620854740929/2048000000000000000) (29862600459820557/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (769507/131072) (774941/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (6033/1024) (2717/131072) (by norm_num) hx15
  have hc15r : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330542709/2500000000) := cos_encl2 _ (6033/1024) (isub (1832391779/2000000000) (2330542709/2500000000) (imul_nn (9241071943/10000000000) (2310764447/2500000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9889131/1250000000) (9889131/1250000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624107659/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2004063761/5000000000) (-3624107659/10000000000) (imul_py (-477065947/1250000000) (-763141521/2000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-95799973/5000000000) (95799973/5000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2330542709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3624107659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (579020893/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (96279021/400000000) := imul_nn (579020893/2500000000) (96279021/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-1034894663/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-458075413/5000000000) := imul_px (-1034894663/10000000000) (-458075413/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (90594691/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (358204383/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-256541363/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (214260691/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (39092114689206552779/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1956754490721357087/51200000000000000) := imul_nn (39092114689206552779/1024000000000000000) (1956754490721357087/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499499/1048576) (543957/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1019/2048) (22229/1048576) (by norm_num) hx16
  have hc16r : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8888684181/10000000000) := cos_encl2 _ (1019/2048) (isub (1085543699/1250000000) (8888684181/10000000000) (imul_nn (4392764797/5000000000) (8787504179/10000000000) pt96.1 hd16.1 (by norm_num)) (imul_px (-50590001/5000000000) (50590001/5000000000) pt96.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (991820811/2000000000) := sin_encl2 _ (1019/2048) (iadd (4585455003/10000000000) (991820811/2000000000) (imul_nn (2385871647/5000000000) (1193203941/2500000000) pt96.2 hd16.1 (by norm_num)) (imul_px (-186288291/10000000000) (186288291/10000000000) pt96.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8888684181/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (991820811/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2124564067/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (444434421/2000000000) := imul_nn (2124564067/10000000000) (444434421/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1121798797/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (247955321/2000000000) := imul_nn (1121798797/10000000000) (247955321/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1288768761/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (200659701/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19126669/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1668297987/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-200659701/1000000000) (-1268631749/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (329194909/2500000000) (11498059613/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (2124564067/625000000) (444434421/125000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (16651603849/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (57282241157/10000000000) := iadd (16651603849/5000000000) (57282241157/10000000000) (iadd (-344908687/5000000000) (21727487477/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35490224893/10000000000) (55318587493/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-417074497/5000000000) (-1470923/312500000) hM hI16 (by norm_num)
  have f3 := icmul (1121798797/625000000) (247955321/125000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15700868749/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (7640791147/2000000000) := isub (15700868749/10000000000) (7640791147/2000000000) (isub (35537294429/10000000000) (56152736487/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1111086053/10000000000) (-261420969/2500000000) hM hr16 (by norm_num)
  have u2 := imul_nn (7723047919/5000000000) (2136162937/1250000000) hT hi16 (by norm_num)
  have hY := iadd (2867001957/2000000000) (802180981/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3656651741/1250000000) (3828852449/1250000000) hT hr16 (by norm_num)
  have v2 := imul_py (-619888303/10000000000) (-110427069/2000000000) hM hi16 (by norm_num)
  have hYI := isub (29805349273/10000000000) (6250141579/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1902575159073/10000000000) (-474581595063/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2153778077/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-52848118077/1250000000) (-100827900373/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (0) (16688773/625000000) hwi hi16 (by norm_num)
  have hZ := iadd (-52848118077/1250000000) (-100761145281/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (478606557/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-58969204287/2500000000) (-26619253121/1250000000) hw hi16 (by norm_num)
  have hZI := isub (26619253121/1250000000) (47271084741/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2884924121/1250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (48015545739/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1184650347/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (24532298931/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2884924121/1250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1184650347/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (65/128) (14115/1024) (2097153/8388608) (2884924121/1250000000) (1184650347/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-17457701/25000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1387202433/2000000000) := imul_px (-17457701/25000000) (-1387202433/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-455323223/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-41588963/500000000) := imul_px (-455323223/5000000000) (-41588963/500000000) hp2 hs2 (by norm_num)
  have hS2 : (7542299/25000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (612797567/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-455323223/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-41588963/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-483667707/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-74119131/156250000) := imul_px (-483667707/1000000000) (-74119131/156250000) hp3 hc3 (by norm_num)
  have hi3 : (1517784421/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1571236009/5000000000) := imul_nn (1517784421/5000000000) (1571236009/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-181975747/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1679636549/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (531230599/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1155346379/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4728838413/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2403267837/5000000000) := imul_nn (4728838413/10000000000) (2403267837/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (288845503/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (253999173/2000000000) := imul_nn (288845503/2500000000) (253999173/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2909080943/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (25015193/80000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (410038051/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3580688623/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4353475137/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-855847751/2000000000) := imul_px (-4353475137/10000000000) (-855847751/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-212895797/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-734672909/10000000000) := imul_px (-212895797/2500000000) (-734672909/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-722197097/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-115233963/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (121436061/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1423007857/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1776857379/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3651977241/10000000000) := imul_nn (1776857379/5000000000) (3651977241/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-224292969/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-104447939/625000000) := imul_px (-224292969/1250000000) (-104447939/625000000) hp6 hs6 (by norm_num)
  have hS6 : (527330141/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2499637611/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (158594367/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (117484869/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-110722663/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-328620557/10000000000) := imul_px (-110722663/2500000000) (-328620557/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (455052179/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (185402053/500000000) := imul_nn (455052179/1250000000) (185402053/500000000) hp7 hs7 (by norm_num)
  have hS7 : (208303739/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1085508527/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (42747949/100000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (19531559/40000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3258941773/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1583073747/5000000000) := imul_px (-3258941773/10000000000) (-1583073747/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1321082499/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-598955371/5000000000) := imul_px (-1321082499/10000000000) (-598955371/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1592511861/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-24878261/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2953712401/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (57577797/156250000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (639778869/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (350487349/2500000000) := imul_nn (639778869/5000000000) (350487349/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-187959819/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1455607131/5000000000) := imul_px (-187959819/625000000) (-1455607131/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-312954123/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101704739/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-53644703/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (386882373/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1446229089/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1489221671/5000000000) := imul_nn (1446229089/5000000000) (1489221671/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (173291439/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (986964791/10000000000) := imul_nn (173291439/2000000000) (986964791/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (515900811/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1692631149/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (203203123/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1760729537/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-39446607/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-21775247/2500000000) := imul_px (-39446607/2000000000) (-21775247/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (579555599/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1479161527/5000000000) := imul_nn (579555599/2000000000) (1479161527/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (119113551/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (329816131/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3710590487/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4719052591/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-135065833/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2615309753/10000000000) := imul_px (-135065833/500000000) (-2615309753/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (208269349/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (951653411/10000000000) := imul_nn (208269349/2500000000) (951653411/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7976141/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (682851557/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4543667883/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2835353001/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1971989329/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1859725491/10000000000) := imul_px (-1971989329/10000000000) (-1859725491/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1947181983/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-917225387/5000000000) := imul_px (-1947181983/10000000000) (-917225387/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2291034969/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-588436967/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (25964859/100000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (959063807/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (532048557/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (645461791/10000000000) := imul_nn (532048557/10000000000) (645461791/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2561629901/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-31068901/125000000) := imul_px (-2561629901/10000000000) (-31068901/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-439746603/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-531412143/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (34855999/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (337685787/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (76364307620854740929/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (29862600459820557/800000000000000) := imul_nn (76364307620854740929/2048000000000000000) (29862600459820557/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (769507/131072) (774941/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (6033/1024) (2717/131072) (by norm_num) hx15
  have hc15r : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330542709/2500000000) := cos_encl2 _ (6033/1024) (isub (1832391779/2000000000) (2330542709/2500000000) (imul_nn (9241071943/10000000000) (2310764447/2500000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9889131/1250000000) (9889131/1250000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624107659/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2004063761/5000000000) (-3624107659/10000000000) (imul_py (-477065947/1250000000) (-763141521/2000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-95799973/5000000000) (95799973/5000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2330542709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3624107659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1133798977/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2356586887/10000000000) := imul_nn (1133798977/5000000000) (2356586887/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1013229743/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-448485919/5000000000) := imul_px (-1013229743/10000000000) (-448485919/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (254305771/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (228146843/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-61148359/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (45377131/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16r : (39092114689206552779/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1956754490721357087/51200000000000000) := imul_nn (39092114689206552779/1024000000000000000) (1956754490721357087/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499499/1048576) (543957/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1019/2048) (22229/1048576) (by norm_num) hx16
  have hc16r : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8888684181/10000000000) := cos_encl2 _ (1019/2048) (isub (1085543699/1250000000) (8888684181/10000000000) (imul_nn (4392764797/5000000000) (8787504179/10000000000) pt96.1 hd16.1 (by norm_num)) (imul_px (-50590001/5000000000) (50590001/5000000000) pt96.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (991820811/2000000000) := sin_encl2 _ (1019/2048) (iadd (4585455003/10000000000) (991820811/2000000000) (imul_nn (2385871647/5000000000) (1193203941/2500000000) pt96.2 hd16.1 (by norm_num)) (imul_px (-186288291/10000000000) (186288291/10000000000) pt96.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8888684181/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (991820811/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2079039239/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1087277857/5000000000) := imul_nn (2079039239/10000000000) (1087277857/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1097761067/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (606605423/5000000000) := imul_nn (1097761067/10000000000) (606605423/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2587650781/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1999865229/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (119387323/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (416745539/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-393723467/2000000000) (-1253393347/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (82192459/500000000) (919119263/400000000) hT hI16 (by norm_num)
  have e3 := icmul (2079039239/625000000) (1087277857/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (32939859669/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (14129369913/2500000000) := iadd (32939859669/10000000000) (14129369913/2500000000) (iadd (-64953631/2000000000) (5431147057/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35629474791/10000000000) (11026600667/2000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-41023389/500000000) (-28914117/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (1097761067/625000000) (606605423/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (16275929489/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (38389294043/10000000000) := isub (16275929489/10000000000) (38389294043/10000000000) (isub (1427492121/400000000) (11190694223/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1070289141/10000000000) (-1007034631/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (151151193/100000000) (16723116301/10000000000) hT hi16 (by norm_num)
  have hY := iadd (14044830159/10000000000) (1571608167/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5725276123/2000000000) (29974466703/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-298563607/5000000000) (-33233001/625000000) hM hi16 (by norm_num)
  have hYI := isub (29158108631/10000000000) (30571593917/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190257393837/1000000000) (-474581289887/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2151412963/10000000000) (4307556153/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-413725302899/10000000000) (-98667312377/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (118086869/5000000000) (104519477/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-413489129161/10000000000) (-394146652123/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (111821799/2500000000) (187340417/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-46164466747/2000000000) (-41678149053/2000000000) hw hi16 (by norm_num)
  have hZI := isub (208838032461/10000000000) (11587951791/500000000) g3 g4 (by norm_num)
  have hPR2 : (22928229619/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (47442217427/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (415566123/2000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (625432951/250000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22928229619/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (415566123/2000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (65/128) (33/64) (14115/1024) (4104431/16777216) (22928229619/10000000000) (415566123/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp129 rp130 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-869246989/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6870449679/10000000000) := imul_px (-869246989/1250000000) (-6870449679/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-207952877/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-37416661/500000000) := imul_px (-207952877/2500000000) (-37416661/500000000) hp2 hs2 (by norm_num)
  have hS2 : (380753011/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3129550321/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-207952877/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-37416661/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp131 rp132 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-948875309/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2305659539/5000000000) := imul_px (-948875309/2000000000) (-2305659539/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1530804897/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3194072201/10000000000) := imul_nn (1530804897/5000000000) (3194072201/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1698352457/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1481768757/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1114899143/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2445738981/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (465231233/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (955591197/2000000000) := imul_nn (465231233/1000000000) (955591197/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1032753853/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (72293369/625000000) := imul_nn (1032753853/10000000000) (72293369/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2953959873/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (824046807/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3262552139/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (720486577/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp135 rp136 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4315697307/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4191779813/10000000000) := imul_px (-4315697307/10000000000) (-4191779813/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-183998689/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-614101923/10000000000) := imul_px (-183998689/2500000000) (-614101923/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-680868717/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-179118517/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2526557383/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1494165481/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt12.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (851847097/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1777029629/5000000000) := imul_nn (851847097/2500000000) (1777029629/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1865690271/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1720367377/10000000000) := imul_px (-1865690271/10000000000) (-1720367377/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1022825477/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2658466673/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (82608389/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (253592717/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-5153739/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-214424113/10000000000) := imul_px (-5153739/156250000) (-214424113/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (70844681/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (732038317/2000000000) := imul_nn (70844681/200000000) (732038317/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (857905829/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (7637633/31250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2101550581/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (492815517/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp141 rp142 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-405328553/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1551755669/5000000000) := imul_px (-405328553/1250000000) (-1551755669/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-599044789/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6631859/62500000) := imul_px (-599044789/5000000000) (-6631859/62500000) hp8 hs8 (by norm_num)
  have hS8 : (-763408383/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-329734389/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (23476653/78125000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (386705773/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp143 rp144 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (71294907/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (640419841/5000000000) := imul_nn (71294907/625000000) (640419841/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-149854881/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-285554171/1000000000) := imul_px (-149854881/500000000) (-285554171/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-193049127/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (77671363/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1978491/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (50575801/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (17632059/62500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (184591951/625000000) := imul_nn (17632059/62500000) (184591951/625000000) hp10 hc10 (by norm_num)
  have hi10 : (147613711/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (108496087/1250000000) := imul_nn (147613711/2000000000) (108496087/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1217515593/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (89371053/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (745982519/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (469871179/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp147 rp148 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-340403/39062500) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (9528239/5000000000) := imul_px (-340403/39062500) (9528239/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (139808747/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2904660437/10000000000) := imul_nn (139808747/500000000) (2904660437/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1173944009/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1796949299/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3542157459/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4784145153/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp149 rp150 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-523240617/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-496035443/2000000000) := imul_px (-523240617/2000000000) (-496035443/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (896524169/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (206212239/2000000000) := imul_nn (896524169/10000000000) (206212239/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-268315067/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1113721383/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1109670407/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1453801587/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp151 rp152 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7232900693108306357/204800000000000000) := imul_nn (9031186687618769079/256000000000000000) (7232900693108306357/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (506163/131072) (511309/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7949/2048) (2573/131072) (by norm_num) hx13
  have hc13r : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1450516813/2000000000) := cos_encl2 _ (7949/2048) (isub (-1503733493/2000000000) (-1450516813/2000000000) (imul_py (-3693168677/5000000000) (-28847321/39062500) pt33.1 hd13.1 (by norm_num)) (imul_nx (-132330111/10000000000) (132330111/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6594773841/10000000000) := sin_encl2 _ (7949/2048) (iadd (-6886066681/10000000000) (-6594773841/10000000000) (imul_py (-3370534843/5000000000) (-1684942709/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-28999399/2000000000) (28999399/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1450516813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6594773841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2003383363/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-7252207/39062500) := imul_px (-2003383363/10000000000) (-7252207/39062500) hp13 hc13 (by norm_num)
  have hi13 : (-458705997/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-168817433/1000000000) := imul_px (-458705997/2500000000) (-168817433/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-227169843/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-742843609/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (65096441/250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2063516009/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp153 rp154 h1 h2
  have hx14r : (116151510719650259/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9302347204730733781/256000000000000000) := imul_nn (116151510719650259/3200000000000000) (9302347204730733781/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5118477/1048576) (5160435/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5019/1024) (20979/1048576) (by norm_num) hx14
  have hc14r : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037531661/5000000000) := cos_encl2 _ (5019/1024) (isub (420417133/2500000000) (1037531661/5000000000) (imul_nn (1878177937/10000000000) (1878553917/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-39301881/2000000000) (39301881/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782416697/10000000000) := sin_encl2 _ (5019/1024) (iadd (-9859551451/10000000000) (-9782416697/10000000000) (imul_py (-2455491743/2500000000) (-1227500147/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37584479/10000000000) (37584479/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1037531661/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9782416697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (3233327/78125000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (532181029/10000000000) := imul_nn (3233327/78125000) (532181029/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2528629451/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2407494813/10000000000) := imul_px (-2528629451/10000000000) (-2407494813/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-928916287/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-10533129/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (75228189/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (343907441/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp155 rp156 h1 h2
  have hx15r : (9535044758077575191/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298298076644165741/8000000000000000) := imul_nn (9535044758077575191/256000000000000000) (298298076644165741/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6113553/1048576) (6157039/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (11983/2048) (21743/1048576) (by norm_num) hx15
  have hc15r : (8992045533/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4583837847/5000000000) := cos_encl2 _ (11983/2048) (isub (8992045533/10000000000) (4583837847/5000000000) (imul_nn (9078884489/10000000000) (4540418369/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-21709739/2500000000) (21709739/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1094046417/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3998689579/10000000000) := sin_encl2 _ (11983/2048) (iadd (-1094046417/2500000000) (-3998689579/10000000000) (imul_py (-261742987/625000000) (-837397491/2000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-47074469/2500000000) (47074469/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (8992045533/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4583837847/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1094046417/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3998689579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1066669209/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2269015603/10000000000) := imul_nn (1066669209/5000000000) (2269015603/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-135389191/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-948678259/10000000000) := imul_px (-135389191/1250000000) (-948678259/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (68876461/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2058353023/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1007885339/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (385429473/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp157 rp158 h1 h2
  have hx16r : (4881142445501481341/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19546057344616205631/512000000000000000) := imul_nn (4881142445501481341/128000000000000000) (19546057344616205631/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (227721/524288) (249975/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (933/2048) (11127/524288) (by norm_num) hx16
  have hc16r : (8884721941/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9073495051/10000000000) := cos_encl2 _ (933/2048) (isub (8884721941/10000000000) (9073495051/10000000000) (imul_nn (2244524323/2500000000) (89801197/100000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-93375351/10000000000) (93375351/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4208133689/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2295147967/5000000000) := sin_encl2 _ (933/2048) (iadd (4208133689/10000000000) (2295147967/5000000000) (imul_nn (4398719383/10000000000) (27498189/62500000) pt42.2 hd16.1 (by norm_num)) (imul_px (-95292847/5000000000) (95292847/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8884721941/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9073495051/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4208133689/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2295147967/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2036830041/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1086101817/5000000000) := imul_nn (2036830041/10000000000) (1086101817/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (964718217/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1098921359/10000000000) := imul_nn (964718217/10000000000) (1098921359/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (462467177/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4230556657/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-21583561/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (373956061/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp159 rp160 h1 h2
  have hx17r : (2493936046104656699/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (79893783089066473089/2048000000000000000) := imul_nn (2493936046104656699/64000000000000000) (79893783089066473089/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (665083/524288) (687621/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1321/1024) (11269/524288) (by norm_num) hx17
  have hc17r : (2563670007/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2977356791/10000000000) := cos_encl2 _ (1321/1024) (isub (2563670007/10000000000) (2977356791/10000000000) (imul_nn (22161547/80000000) (2770833423/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-25815421/1250000000) (25815421/1250000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9546683337/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1208501867/1250000000) := sin_encl2 _ (1321/1024) (iadd (9546683337/10000000000) (1208501867/1250000000) (imul_nn (9606239387/10000000000) (4804229443/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-1191121/200000000) (1191121/200000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (2563670007/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2977356791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9546683337/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1208501867/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (284548197/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (345422713/5000000000) := imul_nn (284548197/5000000000) (345422713/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1059610451/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2243299801/10000000000) := imul_nn (1059610451/5000000000) (2243299801/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2881432279/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4921402083/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (103802689/500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2056540053/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1191902067/5000000000) (-67533569/500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (1427692453/500000000) (28316588357/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (4837319349/5000000000) (5872186121/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (4480585453/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (8378359697/1250000000) := iadd (4480585453/1250000000) (8378359697/1250000000) (iadd (13085022463/5000000000) (27641252667/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39630949431/10000000000) (16940749187/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1992273177/10000000000) (-973150209/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (18013377667/5000000000) (38136096617/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2468003023/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (33728514591/10000000000) := isub (2468003023/10000000000) (33728514591/10000000000) (isub (1015102491/250000000) (2790210797/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-167314127/5000000000) (-133381967/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (29147565609/10000000000) (3861011419/1250000000) hT hi17 (by norm_num)
  have hY := iadd (5762587471/2000000000) (15310663709/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (156545969/200000000) (2378070089/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-543299171/5000000000) (-993384797/10000000000) hM hi17 (by norm_num)
  have hYI := isub (8820683247/10000000000) (5299439349/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1898438684941/10000000000) (-473529090881/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4298095703/10000000000) (537853241/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-32788192051/2500000000) (-107793479229/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (36434457/400000000) (193050571/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-130241906779/10000000000) (-105862973519/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (61150769/2500000000) (594517523/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-212938356207/5000000000) (-10035127471/250000000) hw hi17 (by norm_num)
  have hZI := isub (100412425479/2500000000) (426471229937/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3979115839/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (10420294551/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-862565239/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (31408718213/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3979115839/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (33/64) (17/32) (28199/2048) (1946435/8388608) (3979115839/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp161 rp162 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-86817101/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6898553353/10000000000) := imul_px (-86817101/125000000) (-6898553353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-36229139/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-827287131/10000000000) := imul_px (-36229139/400000000) (-827287131/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (38182899/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3101446647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-36229139/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-827287131/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp163 rp164 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2397670899/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4703084627/10000000000) := imul_px (-2397670899/5000000000) (-4703084627/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (601925279/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3115615783/10000000000) := imul_nn (601925279/2000000000) (3115615783/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-870354939/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-80081899/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6574681/31250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (572082163/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp165 rp166 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2338949621/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4754759521/10000000000) := imul_nn (2338949621/5000000000) (4754759521/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (571468103/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1256315429/10000000000) := imul_nn (571468103/5000000000) (1256315429/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (734297341/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3153121541/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1623417063/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3544644081/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp167 rp168 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4299078233/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-422576953/1000000000) := imul_px (-4299078233/10000000000) (-422576953/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-84094261/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-181373287/2500000000) := imul_px (-84094261/1000000000) (-181373287/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1361888869/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1072647989/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (601472879/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2819150933/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp169 rp170 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3504315671/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3601212851/10000000000) := imul_nn (3504315671/10000000000) (3601212851/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-884700719/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1647936649/10000000000) := imul_px (-884700719/5000000000) (-1647936649/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1071213401/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1264282431/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (318245039/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (292803571/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp171 rp172 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-436208561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32366247/1000000000) := imul_px (-436208561/10000000000) (-32366247/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (896373093/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3652096177/10000000000) := imul_nn (896373093/2500000000) (3652096177/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1706218241/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (275612799/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (84439649/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4823310461/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp173 rp174 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3206426211/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-389390869/1250000000) := imul_px (-3206426211/10000000000) (-389390869/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1299794181/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1178607139/10000000000) := imul_px (-1299794181/10000000000) (-1178607139/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-150020797/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-11377807/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2922188269/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1822351661/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp175 rp176 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (251556093/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (344522299/2500000000) := imul_nn (251556093/2000000000) (344522299/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1478086993/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-572333443/2000000000) := imul_px (-1478086993/5000000000) (-572333443/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-48485501/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (116966159/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-33985717/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (783036107/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp177 rp178 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1420445583/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (45708493/156250000) := imul_nn (1420445583/5000000000) (45708493/156250000) hp10 hc10 (by norm_num)
  have hi10 : (212752479/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (969369149/10000000000) := imul_nn (212752479/2500000000) (969369149/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2598463661/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (848302047/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (817024199/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (219050657/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp179 rp180 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-96786289/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-85484457/10000000000) := imul_px (-96786289/5000000000) (-85484457/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2843997343/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2903419401/10000000000) := imul_nn (2843997343/10000000000) (2903419401/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2404891083/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3307723731/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1830510771/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4655824657/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp181 rp182 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1324690431/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1282513789/5000000000) := imul_px (-1324690431/5000000000) (-1282513789/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (25533143/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (933356823/10000000000) := imul_nn (25533143/312500000) (933356823/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-244489779/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (742696153/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2239041059/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (139729537/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp183 rp184 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-241608309/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-364566037/2000000000) := imul_px (-241608309/1250000000) (-364566037/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-954275643/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-28094639/156250000) := imul_px (-954275643/5000000000) (-28094639/156250000) hp13 hs13 (by norm_num)
  have hS13 : (-2177356251/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-67508377/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (160595677/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (473890573/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp185 rp186 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (260595613/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (632290253/10000000000) := imul_nn (260595613/5000000000) (632290253/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-250935631/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-608697773/2500000000) := imul_px (-250935631/1000000000) (-608697773/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-66246601/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-447843779/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (30087261/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (339083373/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (76364307620854740929/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (29862600459820557/800000000000000) := imul_nn (76364307620854740929/2048000000000000000) (29862600459820557/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (769507/131072) (774941/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (6033/1024) (2717/131072) (by norm_num) hx15
  have hc15r : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330542709/2500000000) := cos_encl2 _ (6033/1024) (isub (1832391779/2000000000) (2330542709/2500000000) (imul_nn (9241071943/10000000000) (2310764447/2500000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9889131/1250000000) (9889131/1250000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624107659/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2004063761/5000000000) (-3624107659/10000000000) (imul_py (-477065947/1250000000) (-763141521/2000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-95799973/5000000000) (95799973/5000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2330542709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3624107659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2220126981/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1153626709/5000000000) := imul_nn (2220126981/10000000000) (1153626709/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1984037/20000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-219548551/2500000000) := imul_px (-1984037/20000000) (-219548551/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (140990489/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1859409639/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-465921989/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (59767411/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-112581443/1250000000) (-268763119/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-6422352417/5000000000) (3295378931/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (6660380943/2000000000) (3460880127/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (19556548337/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (40930796013/10000000000) := iadd (19556548337/10000000000) (40930796013/10000000000) (iadd (-6872678189/5000000000) (6321994743/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1941304101/2500000000) (25630436577/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-115799359/5000000000) (451361927/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-5952111/4000000) (-658645653/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (20486767537/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (8148462559/2000000000) := isub (20486767537/10000000000) (8148462559/2000000000) (isub (7313854477/10000000000) (5172407059/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-8940607/80000000) (-66126829/625000000) hM hr15 (by norm_num)
  have u2 := imul_px (-6837080629/5000000000) (-12091893729/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-14791737133/10000000000) (-13149922993/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30569023797/10000000000) (31803595699/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (16740577/400000000) (480508961/10000000000) hM hi15 (by norm_num)
  have hYI := isub (7522128709/2500000000) (15692540637/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-475642874241/2500000000) (-949161359071/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4302825927/10000000000) (6461334229/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-54871432367/1250000000) (-421451748519/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-640976309/10000000000) (-188935839/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-87922487049/2000000000) (-421829620197/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (955281993/10000000000) (1490793549/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (166709600839/10000000000) (188738612257/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-23472916283/1250000000) (-16521880729/1000000000) g3 g4 (by norm_num)
  have hPR2 : (11844609263/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (45983166691/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (58609159/156250000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (4956034623/2000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11844609263/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (58609159/156250000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (33/64) (67/128) (14115/1024) (2076195/8388608) (11844609263/5000000000) (58609159/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp189 rp190 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1726964689/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-428831079/625000000) := imul_px (-1726964689/2500000000) (-428831079/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-56302311/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-822819313/10000000000) := imul_px (-56302311/625000000) (-822819313/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (773035311/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (196168921/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-56302311/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-822819313/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp191 rp192 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4754360077/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-58286139/125000000) := imul_px (-4754360077/10000000000) (-58286139/125000000) hp3 hc3 (by norm_num)
  have hi3 : (745976381/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (386123657/1250000000) := imul_nn (745976381/2500000000) (386123657/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1662218833/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-47630887/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (520767137/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2266169943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp193 rp194 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2313754531/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2351770579/5000000000) := imul_nn (2313754531/5000000000) (2351770579/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (565312267/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (9942259/80000000) := imul_nn (565312267/5000000000) (9942259/80000000) hp4 hs4 (by norm_num)
  have hS4 : (2965290229/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1589676387/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1606846541/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1754476159/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp195 rp196 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-84907223/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2086484109/5000000000) := imul_px (-84907223/200000000) (-2086484109/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-830435013/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-143285611/2000000000) := imul_px (-830435013/10000000000) (-143285611/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1280070921/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-248403861/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2383258069/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2792524263/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp197 rp198 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3455603831/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1775576773/5000000000) := imul_nn (3455603831/10000000000) (1775576773/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-348961111/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1625029459/10000000000) := imul_px (-348961111/2000000000) (-1625029459/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (217553291/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1278769051/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (319226257/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (291873701/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp199 rp200 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-429627239/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-31877923/1000000000) := imul_px (-429627239/10000000000) (-31877923/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (882849111/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1798497479/5000000000) := imul_nn (882849111/2500000000) (1798497479/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1745905671/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (279844859/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2084924479/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2382244881/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp201 rp202 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3154756647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-766232137/2500000000) := imul_px (-3154756647/10000000000) (-766232137/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-639424403/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-9059489/78125000) := imul_px (-639424403/5000000000) (-9059489/78125000) hp8 hs8 (by norm_num)
  have hS8 : (-44026593/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-206542419/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (361375019/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (360487517/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp203 rp204 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (77273361/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1354635001/10000000000) := imul_nn (77273361/625000000) (1354635001/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2905861799/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2812963309/10000000000) := imul_px (-2905861799/10000000000) (-2812963309/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-431193/25000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (21138613/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-14861647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (791911861/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp205 rp206 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2790243107/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2873190307/10000000000) := imul_nn (2790243107/10000000000) (2873190307/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (208959479/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (952087163/10000000000) := imul_nn (208959479/2500000000) (952087163/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2617765907/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (212603477/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (820976269/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (108999939/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp207 rp208 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-11873751/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-4194897/500000000) := imul_px (-11873751/625000000) (-4194897/500000000) hp11 hc11 (by norm_num)
  have hi11 : (2791215229/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (356191763/1250000000) := imul_nn (2791215229/10000000000) (356191763/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2427785891/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (829439423/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1806095749/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (574191641/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp209 rp210 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1299221843/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2515712097/10000000000) := imul_px (-1299221843/5000000000) (-2515712097/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (400675843/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (915412041/10000000000) := imul_nn (400675843/5000000000) (915412041/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-34131559/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (160409119/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (275846449/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5508945169/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp211 rp212 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1894520157/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-893333323/5000000000) := imul_px (-1894520157/10000000000) (-893333323/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1870687363/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1762384839/10000000000) := imul_px (-1870687363/10000000000) (-1762384839/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-64536811/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-984621051/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2542855821/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (374656033/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp213 rp214 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (12763887/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (619387339/10000000000) := imul_nn (12763887/250000000) (619387339/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2458148801/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1192552631/5000000000) := imul_px (-2458148801/10000000000) (-1192552631/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-194327809/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-22827107/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (4235351/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (340363767/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp215 rp216 h1 h2
  have hx15r : (76364307620854740929/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (29862600459820557/800000000000000) := imul_nn (76364307620854740929/2048000000000000000) (29862600459820557/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (769507/131072) (774941/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (6033/1024) (2717/131072) (by norm_num) hx15
  have hc15r : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330542709/2500000000) := cos_encl2 _ (6033/1024) (isub (1832391779/2000000000) (2330542709/2500000000) (imul_nn (9241071943/10000000000) (2310764447/2500000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9889131/1250000000) (9889131/1250000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624107659/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2004063761/5000000000) (-3624107659/10000000000) (imul_py (-477065947/1250000000) (-763141521/2000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-95799973/5000000000) (95799973/5000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2330542709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3624107659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1086824951/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2258952337/10000000000) := imul_nn (1086824951/5000000000) (2258952337/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-485625569/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-429904857/5000000000) := imul_px (-485625569/5000000000) (-429904857/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (61902743/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (15149749/80000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-443272059/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (250822677/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-902475283/10000000000) (-290169107/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-381883857/312500000) (6914769699/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (3260474853/1000000000) (6776857011/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (19481989823/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (40508885647/10000000000) := iadd (19481989823/10000000000) (40508885647/10000000000) (iadd (-13122758707/10000000000) (414037537/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4261707641/5000000000) (5220671561/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-47813073/2000000000) (211246841/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1456876707/1000000000) (-1289714571/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2099806731/1000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (255694939/62500000) := isub (2099806731/1000000000) (255694939/62500000) (isub (1265769/1562500) (2634242317/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-538265987/5000000000) (-1018898391/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-836743763/625000000) (-11838756897/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-7232216091/5000000000) (-1607206911/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29929078899/10000000000) (31137804919/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (403035803/10000000000) (462861871/10000000000) hM hi15 (by norm_num)
  have hYI := isub (7366554257/2500000000) (7683692279/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380513566971/2000000000) (-1898319056033/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6454238891/10000000000) (1723022461/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-85956201137/2000000000) (-412628103011/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-209185941/2500000000) (-554941729/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-430617749449/10000000000) (-20659152237/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1402925573/10000000000) (243264101/1250000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (10201207279/625000000) (184787117473/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-1833841919/100000000) (-20159150457/1250000000) g3 g4 (by norm_num)
  have hPR2 : (5879624159/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (45445640379/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (922376337/2000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6320529871/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5879624159/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (922376337/2000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (67/128) (17/32) (14115/1024) (2032731/8388608) (5879624159/2500000000) (922376337/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_G4x_c28
end EM

#print axioms EM.RB2_G4x_c28.tile0
#print axioms EM.RB2_G4x_c28.tile1
#print axioms EM.RB2_G4x_c28.tile2
#print axioms EM.RB2_G4x_c28.tile3
#print axioms EM.RB2_G4x_c28.tile4
#print axioms EM.RB2_G4x_c28.tile5
