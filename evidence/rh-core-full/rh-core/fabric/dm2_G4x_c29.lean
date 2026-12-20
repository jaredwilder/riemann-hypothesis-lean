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
namespace RB2_G4x_c29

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

theorem pt0 : ((-2477329129/2500000000) ≤ Real.cos (3355/1024) ∧ Real.cos (3355/1024) ≤ (-1981863303/2000000000)) ∧ ((-134366893/1000000000) ≤ Real.sin (3355/1024) ∧ Real.sin (3355/1024) ≤ (-1343668929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1698594719/2000000000) ≤ Real.cos (5295/2048) ∧ Real.cos (5295/2048) ≤ (-4246486797/5000000000)) ∧ ((1319786903/2500000000) ≤ Real.sin (5295/2048) ∧ Real.sin (5295/2048) ≤ (5279147613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1927531373/2000000000) ≤ Real.cos (553/2048) ∧ Real.cos (553/2048) ≤ (4818828433/5000000000)) ∧ ((1333751301/5000000000) ≤ Real.sin (553/2048) ∧ Real.sin (553/2048) ≤ (2667502603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9789437073/10000000000) ≤ Real.cos (6855/2048) ∧ Real.cos (6855/2048) ≤ (-611839817/625000000)) ∧ ((-2041303949/10000000000) ≤ Real.sin (6855/2048) ∧ Real.sin (6855/2048) ≤ (-510325987/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9125299013/10000000000) ≤ Real.cos (12005/2048) ∧ Real.cos (12005/2048) ≤ (4562649507/5000000000)) ∧ ((-409009999/1000000000) ≤ Real.sin (12005/2048) ∧ Real.sin (12005/2048) ≤ (-4090099989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1333947077/10000000000) ≤ Real.cos (3491/2048) ∧ Real.cos (3491/2048) ≤ (-333486769/2500000000)) ∧ ((9910629909/10000000000) ≤ Real.sin (3491/2048) ∧ Real.sin (3491/2048) ≤ (991062991/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((166138649/625000000) ≤ Real.cos (5101/1024) ∧ Real.cos (5101/1024) ≤ (531643677/2000000000)) ∧ ((-9640221731/10000000000) ≤ Real.sin (5101/1024) ∧ Real.sin (5101/1024) ≤ (-964022173/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4695888771/5000000000) ≤ Real.cos (6075/1024) ∧ Real.cos (6075/1024) ≤ (9391777543/10000000000)) ∧ ((-3434314283/10000000000) ≤ Real.sin (6075/1024) ∧ Real.sin (6075/1024) ≤ (-1717157141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((1935897119/10000000000) ≤ Real.cos (1409/1024) ∧ Real.cos (1409/1024) ≤ (12099357/62500000)) ∧ ((2452706443/2500000000) ≤ Real.sin (1409/1024) ∧ Real.sin (1409/1024) ≤ (9810825773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9579529611/10000000000) ≤ Real.cos (149/512) ∧ Real.cos (149/512) ≤ (2394882403/2500000000)) ∧ ((1434626469/5000000000) ≤ Real.sin (149/512) ∧ Real.sin (149/512) ≤ (2869252939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((2308428139/2500000000) ≤ Real.cos (12061/2048) ∧ Real.cos (12061/2048) ≤ (9233712557/10000000000)) ∧ ((-1919541119/5000000000) ≤ Real.sin (12061/2048) ∧ Real.sin (12061/2048) ≤ (-3839082237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-407125357/2500000000) ≤ Real.cos (111/64) ∧ Real.cos (111/64) ≤ (-1628501427/10000000000)) ∧ ((9866508151/10000000000) ≤ Real.sin (111/64) ∧ Real.sin (111/64) ≤ (1233313519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((4721362647/10000000000) ≤ Real.cos (5329/1024) ∧ Real.cos (5329/1024) ≤ (590170331/1250000000)) ∧ ((-8815255797/10000000000) ≤ Real.sin (5329/1024) ∧ Real.sin (5329/1024) ≤ (-2203813949/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((9303286669/10000000000) ≤ Real.cos (769/2048) ∧ Real.cos (769/2048) ≤ (930328667/1000000000)) ∧ ((916817087/2500000000) ≤ Real.sin (769/2048) ∧ Real.sin (769/2048) ≤ (3667268349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-9692759817/10000000000) ≤ Real.cos (5925/2048) ∧ Real.cos (5925/2048) ≤ (-1211594977/1250000000)) ∧ ((1229878769/5000000000) ≤ Real.sin (5925/2048) ∧ Real.sin (5925/2048) ≤ (2459757539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-6551205031/10000000000) ≤ Real.cos (2047/512) ∧ Real.cos (2047/512) ≤ (-655120503/1000000000)) ∧ ((-151104881/200000000) ≤ Real.sin (2047/512) ∧ Real.sin (2047/512) ≤ (-7555244049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((4762349949/5000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (9524699899/10000000000)) ∧ ((-761581079/2500000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-609264863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((8356160707/10000000000) ≤ Real.cos (1191/2048) ∧ Real.cos (1191/2048) ≤ (2089040177/2500000000)) ∧ ((1373284799/2500000000) ≤ Real.sin (1191/2048) ∧ Real.sin (1191/2048) ≤ (5493139197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((189085131/1250000000) ≤ Real.cos (1453/1024) ∧ Real.cos (1453/1024) ≤ (1512681049/10000000000)) ∧ ((247123193/250000000) ≤ Real.sin (1453/1024) ∧ Real.sin (1453/1024) ≤ (9884927721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-594956467/1000000000) ≤ Real.cos (2261/1024) ∧ Real.cos (2261/1024) ≤ (-5949564669/10000000000)) ∧ ((2009394813/2500000000) ≤ Real.sin (2261/1024) ∧ Real.sin (2261/1024) ≤ (8037579253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-1228207337/1250000000) ≤ Real.cos (6051/2048) ∧ Real.cos (6051/2048) ≤ (-1965131739/2000000000)) ∧ ((232393497/1250000000) ≤ Real.sin (6051/2048) ∧ Real.sin (6051/2048) ≤ (1859147977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1402416651/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3481945501/5000000000) := imul_px (-1402416651/2000000000) (-3481945501/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-19759997/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-226823649/2500000000) := imul_px (-19759997/200000000) (-226823649/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (597583349/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1518054499/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-19759997/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-226823649/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-308054943/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4836104973/10000000000) := imul_px (-308054943/625000000) (-4836104973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (298115847/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3088872937/10000000000) := imul_nn (298115847/1000000000) (3088872937/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1940962343/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-71999839/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (99657931/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2181578341/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2376300093/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1208257767/2500000000) := imul_nn (2376300093/5000000000) (1208257767/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (31713799/250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1385061427/10000000000) := imul_nn (31713799/250000000) (1385061427/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2811637843/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3033035093/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (163085529/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (445829971/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1097328117/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-862346411/2000000000) := imul_px (-1097328117/2500000000) (-862346411/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-15113891/156250000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-26491007/312500000) := imul_px (-15113891/156250000) (-26491007/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-12621397/80000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-639348481/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (573605389/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (339865943/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1825359303/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3748244999/10000000000) := imul_nn (1825359303/5000000000) (3748244999/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-215096291/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-199515741/1250000000) := imul_px (-215096291/1250000000) (-199515741/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2073043981/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2469548037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (143412807/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (70175101/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-560013287/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-220768137/5000000000) := imul_px (-560013287/10000000000) (-220768137/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (920384597/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (234586363/625000000) := imul_nn (920384597/2500000000) (234586363/625000000) hp7 hs7 (by norm_num)
  have hS7 : (756515347/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2028011763/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (265949351/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (38095183/78125000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3271735989/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1587730499/5000000000) := imul_px (-3271735989/10000000000) (-1587730499/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1443582251/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1319429883/10000000000) := imul_px (-1443582251/10000000000) (-1319429883/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-351741059/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-229489847/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (562321473/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3556753541/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1400979681/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (762652379/5000000000) := imul_nn (1400979681/10000000000) (762652379/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-602738197/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1456767683/5000000000) := imul_px (-602738197/2000000000) (-1456767683/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-178862807/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (377855523/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-10104181/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (25728727/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (145431461/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (749722299/2500000000) := imul_nn (145431461/500000000) (749722299/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (197356363/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (277298099/2500000000) := imul_nn (197356363/2000000000) (277298099/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1275451803/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3376744719/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (156939639/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1752410571/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-77259663/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-196022933/10000000000) := imul_px (-77259663/2500000000) (-196022933/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (183973323/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (94030901/312500000) := imul_nn (183973323/625000000) (94030901/312500000) hp11 hs11 (by norm_num)
  have hS11 : (1120932477/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1590360893/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3728271363/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4761399403/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1392435857/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2700472361/10000000000) := imul_px (-1392435857/5000000000) (-2700472361/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (747331321/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (108420143/1250000000) := imul_nn (747331321/10000000000) (108420143/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-13575169/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (19209977/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1118900671/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5628760547/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-387432437/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-113779489/625000000) := imul_px (-387432437/2000000000) (-113779489/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2060165243/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-389168453/2000000000) := imul_px (-2060165243/10000000000) (-389168453/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-496033789/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1340222399/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2415437441/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1841459141/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (644981521/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (381157971/5000000000) := imul_nn (644981521/10000000000) (381157971/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-129538183/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-501871033/2000000000) := imul_px (-129538183/500000000) (-501871033/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-57349607/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-577906457/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-175326219/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1173563117/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2300484/9765625) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (244330799/1000000000) := imul_nn (2300484/9765625) (244330799/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-468472863/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-204707067/2500000000) := imul_px (-468472863/5000000000) (-204707067/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (16265881/312500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1865401533/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-222454389/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (354734849/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (207180411/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1086022933/5000000000) := imul_nn (207180411/1000000000) (1086022933/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (606064857/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (166224149/1250000000) := imul_nn (606064857/5000000000) (166224149/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (1296156151/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4037447399/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (99857769/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1684528041/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (1999540317567011037/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80069442316398013971/2048000000000000000) := imul_nn (1999540317567011037/51200000000000000) (80069442316398013971/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1420197/1048576) (1465435/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1409/1024) (22619/1048576) (by norm_num) hx17
  have hc17r : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2147528007/10000000000) := cos_encl2 _ (1409/1024) (isub (1723815831/10000000000) (2147528007/10000000000) (imul_nn (967723359/5000000000) (12099357/62500000) pt45.1 hd17.1 (by norm_num)) (imul_px (-211630887/10000000000) (211630887/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852585319/10000000000) := sin_encl2 _ (1409/1024) (iadd (610423979/625000000) (9852585319/10000000000) (imul_nn (980854321/1000000000) (9810825773/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-20879773/5000000000) (20879773/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2147528007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9852585319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (408934053/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (520852359/10000000000) := imul_nn (408934053/10000000000) (520852359/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (463387139/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2389604367/10000000000) := imul_nn (463387139/2000000000) (2389604367/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (600249271/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2279149879/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (302099183/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (509266551/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-2279149879/10000000000) (-73858797/500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (266508123/80000000) (56220242179/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (6951878901/10000000000) (8854490103/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (37986244397/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (31798778171/5000000000) := iadd (37986244397/10000000000) (31798778171/5000000000) (iadd (3879295687/1250000000) (54743066239/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41369719043/10000000000) (15725355159/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-509266551/2500000000) (-1189515533/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (7877581363/2000000000) (40623274239/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1935960337/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1022023201/400000000) := isub (1935960337/10000000000) (1022023201/400000000) (isub (2659952161/625000000) (1623462171/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-13021309/500000000) (-201272229/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (3992132243/1250000000) (16487453373/5000000000) hT hi17 (by norm_num)
  have hY := iadd (7919157941/2500000000) (32773634517/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2818410233/5000000000) (7187406503/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-149350273/1250000000) (-1140366787/10000000000) hM hi17 (by norm_num)
  have hYI := isub (6777187253/10000000000) (8382208687/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1906750395299/10000000000) (-237812129259/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2156143189/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-49656772071/5000000000) (-9724947787/1250000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (515232919/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-49656772071/5000000000) (-77284349377/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (112303227/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-455637907139/10000000000) (-440796328787/10000000000) hw hi17 (by norm_num)
  have hZI := isub (440796328787/10000000000) (227875105183/5000000000) g3 g4 (by norm_num)
  have hPR2 : (21112596039/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (47380395611/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-9437769/1000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (12198028029/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21112596039/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (28261/2048) (4069075/16777216) (21112596039/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6974213717/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6926282299/10000000000) := imul_px (-6974213717/10000000000) (-6926282299/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-982664047/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-225598681/2500000000) := imul_px (-982664047/10000000000) (-225598681/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3025786283/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3073717701/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-982664047/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-225598681/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2443378037/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-599346821/1250000000) := imul_px (-2443378037/5000000000) (-599346821/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2955680841/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (76561873/250000000) := imul_nn (2955680841/10000000000) (76561873/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1860969791/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1721056867/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (986508397/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (540020049/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1175351249/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (956194059/2000000000) := imul_nn (1175351249/2500000000) (956194059/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (125488707/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (42816929/312500000) := imul_nn (125488707/1000000000) (42816929/312500000) hp4 hs4 (by norm_num)
  have hS4 : (568087041/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (764978357/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (403487983/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (882555481/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2167234007/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-532232087/1250000000) := imul_px (-2167234007/5000000000) (-532232087/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-955202749/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-104640001/1250000000) := imul_px (-955202749/10000000000) (-104640001/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1494032809/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-299485817/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (454540223/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (673275479/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (143998867/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3696142139/10000000000) := imul_nn (143998867/400000000) (3696142139/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-339370117/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-98371183/625000000) := imul_px (-339370117/2000000000) (-98371183/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1052969433/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2498198871/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57585053/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (279790747/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-275782077/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-434874613/10000000000) := imul_px (-275782077/5000000000) (-434874613/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1812996659/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3696753113/10000000000) := imul_nn (1812996659/5000000000) (3696753113/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (194296839/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1031662129/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (525230481/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4815916101/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1609506931/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1562145313/5000000000) := imul_px (-1609506931/5000000000) (-1562145313/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1420319761/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1298168177/10000000000) := imul_px (-1420319761/10000000000) (-1298168177/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-33292783/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-33155199/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2781524087/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (879436981/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (344283991/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1499345103/10000000000) := imul_nn (344283991/2500000000) (1499345103/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-740600001/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2863948983/10000000000) := imul_px (-740600001/2500000000) (-2863948983/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-143751593/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (87675747/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-180875917/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (653798941/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (714193507/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (294542449/1000000000) := imul_nn (714193507/2500000000) (294542449/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (484594709/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (544708763/5000000000) := imul_nn (484594709/5000000000) (544708763/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1284635421/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (135352129/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (788313501/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1743216467/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-303303151/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-19238493/1000000000) := imul_px (-303303151/10000000000) (-19238493/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (722235801/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (295314449/1000000000) := imul_nn (722235801/2500000000) (295314449/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2265967691/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (638283659/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (735451341/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4696360957/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-54626581/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-132427637/500000000) := imul_px (-54626581/200000000) (-132427637/500000000) hp12 hc12 (by norm_num)
  have hi12 : (146592607/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (425342517/5000000000) := imul_nn (146592607/2000000000) (425342517/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-465361359/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (108573111/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (220510987/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5547045991/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-949365233/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-892177463/5000000000) := imul_px (-949365233/5000000000) (-892177463/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-504823311/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-238404763/1250000000) := imul_px (-504823311/2500000000) (-238404763/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-94563673/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1241489371/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (74716453/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3639807887/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (631819769/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (373379849/5000000000) := imul_nn (631819769/10000000000) (373379849/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-507579019/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1229074127/5000000000) := imul_px (-507579019/2000000000) (-1229074127/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-216534007/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-494729673/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-146968599/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1181659633/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2306380747/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2392158753/10000000000) := imul_nn (2306380747/10000000000) (2392158753/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-91733131/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-801686661/10000000000) := imul_px (-91733131/1000000000) (-801686661/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (574108691/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (47435727/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1064299909/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (94993243/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (405481963/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (531375893/2500000000) := imul_nn (405481963/2000000000) (531375893/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (296539097/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (130129857/1000000000) := imul_nn (296539097/2500000000) (130129857/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (1300759253/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1005733163/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121856479/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (840635771/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp78 rp79 h1 h2
  have hx17r : (1999540317567011037/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80069442316398013971/2048000000000000000) := imul_nn (1999540317567011037/51200000000000000) (80069442316398013971/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1420197/1048576) (1465435/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1409/1024) (22619/1048576) (by norm_num) hx17
  have hc17r : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2147528007/10000000000) := cos_encl2 _ (1409/1024) (isub (1723815831/10000000000) (2147528007/10000000000) (imul_nn (967723359/5000000000) (12099357/62500000) pt45.1 hd17.1 (by norm_num)) (imul_px (-211630887/10000000000) (211630887/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852585319/10000000000) := sin_encl2 _ (1409/1024) (iadd (610423979/625000000) (9852585319/10000000000) (imul_nn (980854321/1000000000) (9810825773/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-20879773/5000000000) (20879773/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2147528007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9852585319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (639971/16000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (127362567/2500000000) := imul_nn (639971/16000000) (127362567/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2266214507/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2337293021/10000000000) := imul_nn (2266214507/10000000000) (2337293021/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (3001500381/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (113309573/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1194035493/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4018564563/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-2230782219/10000000000) (-1453851747/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32917599577/10000000000) (866460061/156250000) hT hI17 (by norm_num)
  have e3 := icmul (10879507/16000000) (2165163639/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (37486509233/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (62660246713/10000000000) := iadd (37486509233/10000000000) (62660246713/10000000000) (iadd (15343408679/5000000000) (53999592157/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41373220583/10000000000) (15635946497/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-988943623/5000000000) (-1156721883/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (38525646619/10000000000) (39733981357/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2795961109/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (5199205323/2000000000) := isub (2795961109/10000000000) (5199205323/2000000000) (isub (21264971233/5000000000) (32260836617/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-125372527/5000000000) (-9687061/500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (15618953987/5000000000) (32253045931/10000000000) hT hi17 (by norm_num)
  have hY := iadd (774679073/250000000) (32059304711/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1378355509/2500000000) (3515032721/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1150386409/10000000000) (-1097697651/10000000000) hM hi17 (by norm_num)
  have hYI := isub (6611119687/10000000000) (8180451851/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-476687293649/2500000000) (-237811976671/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (538444519/2500000000) (4312286377/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-97139387801/10000000000) (-76096384261/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (61011539/1250000000) (503953843/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-96651295489/10000000000) (-3003539063/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (86147219/10000000000) (109844773/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-445663153859/10000000000) (-53893295147/1250000000) hw hi17 (by norm_num)
  have hZI := isub (86246501679/2000000000) (89176568681/2000000000) g3 g4 (by norm_num)
  have hPR2 : (1311442251/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (23399292243/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (204905007/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4975233397/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1311442251/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (204905007/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (65/128) (33/64) (28261/2048) (1989999/8388608) (1311442251/625000000) (204905007/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7001810039/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3476502593/5000000000) := imul_px (-7001810039/10000000000) (-3476502593/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-531341213/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-982629533/10000000000) := imul_px (-531341213/5000000000) (-982629533/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2998189961/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1523497407/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-531341213/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-982629533/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt81.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4978035841/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-977271753/2000000000) := imul_px (-4978035841/10000000000) (-977271753/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (579952591/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (300733217/1000000000) := imul_nn (579952591/2000000000) (300733217/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-49496147/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1839363951/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1837080529/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2024702637/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt82.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt82.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt82.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt82.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (188910877/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4805057949/10000000000) := imul_nn (188910877/400000000) (4805057949/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1368586553/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1485681971/10000000000) := imul_nn (1368586553/10000000000) (1485681971/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (548585209/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1482846999/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1602833541/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (109699519/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt83.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt83.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt83.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt83.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-109174833/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-535898297/1250000000) := imul_px (-109174833/250000000) (-535898297/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-214673789/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-953489041/10000000000) := imul_px (-214673789/2000000000) (-953489041/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-64962691/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-660746189/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2132298137/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2556895567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt84.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1847891617/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1895530789/5000000000) := imul_nn (1847891617/5000000000) (1895530789/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-161880149/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-74729061/500000000) := imul_px (-161880149/1000000000) (-74729061/500000000) hp6 hs6 (by norm_num)
  have hS6 : (2071715959/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6173923/25000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (513496647/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1062314347/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt85.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt85.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt85.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt85.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-167760629/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-275736451/5000000000) := imul_px (-167760629/2500000000) (-275736451/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (146539623/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1869177911/5000000000) := imul_nn (146539623/400000000) (1869177911/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1400673443/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (959048149/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2088493611/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4800670169/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt86.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-807142141/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3129196261/10000000000) := imul_px (-807142141/2500000000) (-3129196261/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-772226703/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1418636119/10000000000) := imul_px (-772226703/5000000000) (-1418636119/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1827895121/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1211099963/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (329066727/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (67640681/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt87.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt87.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt87.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt87.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (74934893/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1622710779/10000000000) := imul_nn (74934893/500000000) (1622710779/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-296462239/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-178890669/625000000) := imul_px (-296462239/1000000000) (-178890669/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-329197261/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (6431419/156250000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-166044287/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (259891673/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt88.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt88.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt88.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt88.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2869076801/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1481153273/5000000000) := imul_nn (2869076801/10000000000) (1481153273/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (272035647/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (605655673/5000000000) := imul_nn (272035647/2500000000) (605655673/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (126993977/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1686958681/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (378027007/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (432773673/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt89.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt89.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt89.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt89.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-104376211/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-151130921/5000000000) := imul_px (-104376211/2500000000) (-151130921/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1465327563/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1499922363/5000000000) := imul_nn (1465327563/5000000000) (1499922363/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (265296837/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (19197847/62500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (184335457/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2365469709/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt90.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt90.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt90.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt90.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-702885077/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-273054611/1000000000) := imul_px (-702885077/2500000000) (-273054611/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (80524551/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1907973/25000000) := imul_nn (80524551/1250000000) (1907973/25000000) hp12 hs12 (by norm_num)
  have hS12 : (-172291403/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (34110941/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1082726387/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2747064309/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt91.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt91.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt91.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt91.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-928845621/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-54396491/312500000) := imul_px (-928845621/5000000000) (-54396491/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-2130751251/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2018884853/10000000000) := imul_px (-2130751251/10000000000) (-2018884853/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1273428427/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-699789151/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2200154297/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (695048753/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt92.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt92.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt92.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt92.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (37229903/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (107904981/1250000000) := imul_nn (37229903/500000000) (107904981/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-640691273/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2477801003/10000000000) := imul_px (-640691273/2500000000) (-2477801003/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-901129397/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-268169227/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-72522159/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (498721381/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (478268289/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (247553469/1000000000) := imul_nn (478268289/2000000000) (247553469/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-837416723/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-720132317/10000000000) := imul_px (-837416723/10000000000) (-720132317/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (589082651/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (484799059/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-600013759/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (55462089/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1007697189/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (211808697/1000000000) := imul_nn (1007697189/5000000000) (211808697/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (650159521/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (708734953/5000000000) := imul_nn (650159521/5000000000) (708734953/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2604477029/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2028641603/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (25072881/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1694780351/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20017360579086538759/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20039317982515946103/512000000000000000) := imul_nn (20017360579086538759/512000000000000000) (20039317982515946103/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (732583/524288) (755289/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1453/1024) (11353/524288) (by norm_num) hx17
  have hc17r : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (34534611/200000000) := cos_encl2 _ (1453/1024) (isub (1298276897/10000000000) (34534611/200000000) (imul_nn (756163199/5000000000) (1512681049/10000000000) pt95.1 hd17.1 (by norm_num)) (imul_px (-214049501/10000000000) (214049501/10000000000) pt95.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239710439/1250000000) := sin_encl2 _ (1453/1024) (iadd (9849854401/10000000000) (1239710439/1250000000) (imul_nn (617663137/625000000) (9884927721/10000000000) pt95.2 hd17.1 (by norm_num)) (imul_px (-32755791/10000000000) (32755791/10000000000) pt95.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (34534611/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1239710439/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (76996281/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (104698481/2500000000) := imul_nn (76996281/2500000000) (104698481/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2336642239/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2405393007/10000000000) := imul_nn (2336642239/10000000000) (2405393007/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2912462153/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (447607713/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2436933763/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2050086679/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp97 rp98 h1 h2
  have hx18r : (10210599531234615683/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1022179972180295269/25600000000000000) := imul_nn (10210599531234615683/256000000000000000) (1022179972180295269/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2292227/1048576) (2338301/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2261/1024) (23037/1048576) (by norm_num) hx18
  have hc18r : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2885772427/5000000000) := cos_encl2 _ (2261/1024) (isub (-6126148641/10000000000) (-2885772427/5000000000) (imul_py (-594956467/1000000000) (-237925153/400000000) pt96.1 hd18.1 (by norm_num)) (imul_px (-176583971/10000000000) (176583971/10000000000) pt96.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8168289971/10000000000) := sin_encl2 _ (2261/1024) (iadd (7904928777/10000000000) (8168289971/10000000000) (imul_nn (1607127899/2000000000) (8037579253/10000000000) pt96.2 hd18.1 (by norm_num)) (imul_nx (-65355359/5000000000) (65355359/5000000000) pt96.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2885772427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8168289971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-144394791/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-132999113/1000000000) := imul_px (-144394791/1000000000) (-132999113/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (1821606767/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1925285513/10000000000) := imul_nn (1821606767/10000000000) (1925285513/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1468514243/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1573043/5000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (425854053/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6025458871/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (83212789990196167239/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2603252112456320941/64000000000000000) := imul_nn (83212789990196167239/2048000000000000000) (2603252112456320941/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (6005/2048) (6097/2048) hx19r (by norm_num)
  have hd19 := dtrig _ (6051/2048) (23/1024) (by norm_num) hx19
  have hc19r : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2445355499/2500000000) := cos_encl2 _ (6051/2048) (isub (-9867416903/10000000000) (-2445355499/2500000000) (imul_py (-1228207337/1250000000) (-9823180203/10000000000) pt99.1 hd19.1 (by norm_num)) (imul_px (-41758207/10000000000) (41758207/10000000000) pt99.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2079841483/10000000000) := sin_encl2 _ (6051/2048) (iadd (327597101/2000000000) (2079841483/10000000000) (imul_nn (1858679011/10000000000) (1859147977/10000000000) pt99.2 hd19.1 (by norm_num)) (imul_nx (-110346753/5000000000) (110346753/5000000000) pt99.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2445355499/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (2079841483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1131871133/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2192979753/10000000000) := imul_px (-1131871133/5000000000) (-2192979753/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (91808457/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (477148693/10000000000) := imul_nn (91808457/2500000000) (477148693/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-795228023/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (953106247/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2312887179/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1625651891/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-119138281/2500000000) (99403503/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (63832523989/10000000000) (11228745923/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-21505551527/5000000000) (-41666615307/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (20344867811/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (48560966089/10000000000) := iadd (20344867811/10000000000) (48560966089/10000000000) (iadd (12671194173/2000000000) (22556895349/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1373205031/1250000000) (13166641573/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1625651891/5000000000) (-569187079/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (1744360683/2500000000) (9065825167/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-17774717099/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (9440502623/10000000000) := isub (-17774717099/10000000000) (9440502623/10000000000) (isub (-2177222983/2500000000) (3283589071/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (539678611/5000000000) (1131871133/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (5067575787/10000000000) (3295774127/5000000000) hT hi19 (by norm_num)
  have hY := iadd (6146933009/10000000000) (7723419387/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31272361421/10000000000) (-7565405371/2500000000) hT hr19 (by norm_num)
  have v2 := imul_py (-238574347/10000000000) (-180747899/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-15545806761/5000000000) (-30023047137/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910930213929/10000000000) (-953336135149/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2158508301/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (418129368437/10000000000) (86517069853/2000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (51496471/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (418129368437/10000000000) (432688342207/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-61078831/1250000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-455898927/50000000) (-8752431957/1250000000) hw hi19 (by norm_num)
  have hZI := isub (4345676563/625000000) (455898927/50000000) g3 g4 (by norm_num)
  have hPR2 : (3663411771/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2961578467/625000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2458233773/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (6346555181/2500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3663411771/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (7073/512) (15035/65536) (3663411771/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt80.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt80.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt80.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt80.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3481997991/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-864431909/1250000000) := imul_px (-3481997991/5000000000) (-864431909/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-1056943291/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-244330703/2500000000) := imul_px (-1056943291/10000000000) (-244330703/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1518002009/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (385568091/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1056943291/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-244330703/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt81.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt81.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt81.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt81.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-197419709/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4844598881/10000000000) := imul_px (-197419709/400000000) (-4844598881/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2874980951/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2981631013/10000000000) := imul_nn (2874980951/10000000000) (2981631013/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1899488707/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1760054153/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (90901883/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2004308201/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt82.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt82.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt82.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt82.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2335949023/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2376649249/5000000000) := imul_nn (2335949023/5000000000) (2376649249/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1353844087/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1469678401/10000000000) := imul_nn (1353844087/10000000000) (1469678401/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2772409339/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (598648869/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3171881747/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1736993301/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt83.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt83.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt83.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt83.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-134763367/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4233617717/10000000000) := imul_px (-134763367/312500000) (-4233617717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-529978601/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-941575137/10000000000) := imul_px (-529978601/5000000000) (-941575137/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-308003681/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-310093343/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (422384909/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (506482293/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt84.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt84.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt84.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt84.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3644409881/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1869181771/5000000000) := imul_nn (3644409881/10000000000) (1869181771/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-199537397/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-736902873/5000000000) := imul_px (-199537397/1250000000) (-736902873/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (526097869/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (249799017/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (515625369/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1058605719/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt85.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt85.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt85.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt85.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-660918243/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-8486759/156250000) := imul_px (-660918243/10000000000) (-8486759/156250000) hp7 hc7 (by norm_num)
  have hi7 : (18041089/50000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3681953829/10000000000) := imul_nn (18041089/50000000) (3681953829/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1443473233/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (977418797/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4123843169/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1185139887/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt86.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt86.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt86.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt86.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-397067757/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3078771413/10000000000) := imul_px (-397067757/1250000000) (-3078771413/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-379891359/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1395775773/10000000000) := imul_px (-379891359/2500000000) (-1395775773/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1733068823/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1123933819/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2604277733/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (133791351/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt87.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt87.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt87.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt87.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (736595523/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1595093339/10000000000) := imul_nn (736595523/5000000000) (1595093339/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2914166523/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2813537151/10000000000) := imul_px (-2914166523/10000000000) (-2813537151/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-259877777/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2944747/62500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-30988879/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (16601457/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt88.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt88.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt88.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt88.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (88060211/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1454747021/5000000000) := imul_nn (88060211/312500000) (1454747021/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (534371563/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1189715881/10000000000) := imul_nn (534371563/5000000000) (1189715881/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (102321959/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1690326781/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (11857099/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (344192501/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt89.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt89.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt89.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt89.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-4097563/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-59330429/2000000000) := imul_px (-4097563/100000000) (-59330429/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (719066227/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2944170091/10000000000) := imul_nn (719066227/2500000000) (2944170091/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (85931707/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3084001417/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (908779811/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1166283149/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt90.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt90.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt90.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt90.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2757484907/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2678048287/10000000000) := imul_px (-2757484907/10000000000) (-2678048287/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (631811007/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (93564491/1250000000) := imul_nn (631811007/10000000000) (93564491/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-76149029/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (40595313/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4266930251/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1353412131/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt91.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt91.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt91.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt91.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-910418081/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-426538419/2500000000) := imul_px (-910418081/5000000000) (-426538419/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-522119721/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1978831579/10000000000) := imul_px (-522119721/2500000000) (-1978831579/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1215014197/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-650100273/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2178451367/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (686963389/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt92.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt92.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt92.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt92.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (182350873/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (169124819/2000000000) := imul_nn (182350873/2500000000) (169124819/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2510467881/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2427237999/10000000000) := imul_px (-2510467881/10000000000) (-2427237999/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-850312451/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-454576451/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-166008257/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (503789473/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp74 rp75 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (585320089/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (484742161/2000000000) := imul_nn (585320089/2500000000) (484742161/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-81988589/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-352528421/5000000000) := imul_px (-81988589/1000000000) (-352528421/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (320327727/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (984567177/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-287975601/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37815263/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp76 rp77 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (986104411/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (20727009/100000000) := imul_nn (986104411/5000000000) (20727009/100000000) hp16 hc16 (by norm_num)
  have hi16 : (1272456009/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (17338707/125000000) := imul_nn (1272456009/10000000000) (17338707/125000000) hp16 hs16 (by norm_num)
  have hS16 : (653216069/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2020917627/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (24110721/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (211202333/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp78 rp79 h1 h2
  have hx17r : (20017360579086538759/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20039317982515946103/512000000000000000) := imul_nn (20017360579086538759/512000000000000000) (20039317982515946103/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (732583/524288) (755289/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1453/1024) (11353/524288) (by norm_num) hx17
  have hc17r : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (34534611/200000000) := cos_encl2 _ (1453/1024) (isub (1298276897/10000000000) (34534611/200000000) (imul_nn (756163199/5000000000) (1512681049/10000000000) pt95.1 hd17.1 (by norm_num)) (imul_px (-214049501/10000000000) (214049501/10000000000) pt95.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239710439/1250000000) := sin_encl2 _ (1453/1024) (iadd (9849854401/10000000000) (1239710439/1250000000) (imul_nn (617663137/625000000) (9884927721/10000000000) pt95.2 hd17.1 (by norm_num)) (imul_px (-32755791/10000000000) (32755791/10000000000) pt95.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (34534611/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1239710439/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (301242869/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (12800813/312500000) := imul_nn (301242869/10000000000) (12800813/312500000) hp17 hc17 (by norm_num)
  have hi17 : (457097929/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2352736029/10000000000) := imul_nn (457097929/2000000000) (2352736029/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (582821429/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (445146127/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (9624173/40000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4042354693/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp102 rp103 h1 h2
  have hx18r : (10210599531234615683/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1022179972180295269/25600000000000000) := imul_nn (10210599531234615683/256000000000000000) (1022179972180295269/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2292227/1048576) (2338301/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2261/1024) (23037/1048576) (by norm_num) hx18
  have hc18r : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2885772427/5000000000) := cos_encl2 _ (2261/1024) (isub (-6126148641/10000000000) (-2885772427/5000000000) (imul_py (-594956467/1000000000) (-237925153/400000000) pt96.1 hd18.1 (by norm_num)) (imul_px (-176583971/10000000000) (176583971/10000000000) pt96.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8168289971/10000000000) := sin_encl2 _ (2261/1024) (iadd (7904928777/10000000000) (8168289971/10000000000) (imul_nn (1607127899/2000000000) (8037579253/10000000000) pt96.2 hd18.1 (by norm_num)) (imul_nx (-65355359/5000000000) (65355359/5000000000) pt96.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2885772427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8168289971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-352926907/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1300295079/10000000000) := imul_px (-352926907/2500000000) (-1300295079/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (890466959/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (470574497/2500000000) := imul_nn (890466959/5000000000) (470574497/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1502399517/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3151166191/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (261686073/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5924652681/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp104 rp105 h1 h2
  have hx19r : (83212789990196167239/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2603252112456320941/64000000000000000) := imul_nn (83212789990196167239/2048000000000000000) (2603252112456320941/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (6005/2048) (6097/2048) hx19r (by norm_num)
  have hd19 := dtrig _ (6051/2048) (23/1024) (by norm_num) hx19
  have hc19r : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2445355499/2500000000) := cos_encl2 _ (6051/2048) (isub (-9867416903/10000000000) (-2445355499/2500000000) (imul_py (-1228207337/1250000000) (-9823180203/10000000000) pt99.1 hd19.1 (by norm_num)) (imul_px (-41758207/10000000000) (41758207/10000000000) pt99.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2079841483/10000000000) := sin_encl2 _ (6051/2048) (iadd (327597101/2000000000) (2079841483/10000000000) (imul_nn (1858679011/10000000000) (1859147977/10000000000) pt99.2 hd19.1 (by norm_num)) (imul_nx (-110346753/5000000000) (110346753/5000000000) pt99.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2445355499/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (2079841483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2212262621/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-267888693/1250000000) := imul_px (-2212262621/10000000000) (-267888693/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (358882621/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (466297879/10000000000) := imul_nn (358882621/10000000000) (466297879/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-11091611/156250000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1008056647/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4545859789/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (39943441/62500000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-496152881/10000000000) (349385747/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (31364878783/5000000000) (11035935867/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-42032989799/10000000000) (-5089885167/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (10100307443/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (47917791347/10000000000) := iadd (10100307443/5000000000) (47917791347/10000000000) (iadd (12446720937/2000000000) (88636872683/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-612898161/625000000) (6962875649/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-3145545979/10000000000) (-440380167/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (6818769799/10000000000) (8859659701/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-8232064721/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5126263739/5000000000) := isub (-8232064721/5000000000) (5126263739/5000000000) (isub (-7604469741/10000000000) (17071297277/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (207613737/2000000000) (1088848009/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (4952334839/10000000000) (402603137/625000000) hT hi19 (by norm_num)
  have hY := iadd (1497600881/2500000000) (7530498201/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15280599139/5000000000) (-2957344669/1000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-57376497/2500000000) (-173833769/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-30387364509/10000000000) (-14671970351/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955464496613/5000000000) (-953335524797/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (539035797/2500000000) (2158508301/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (81724098473/2000000000) (42274767831/1000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (77380231/10000000000) (201301569/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (102174468149/2500000000) (422948979879/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-955037447/10000000000) (-28880319/625000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-89106213647/10000000000) (-34213555183/5000000000) hw hi19 (by norm_num)
  have hZI := isub (67472072919/10000000000) (88644128543/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18227900313/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (46777628971/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1496228947/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (25834999771/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18227900313/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (65/128) (33/64) (7073/512) (3761431/16777216) (18227900313/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp106 rp107 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6936549281/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3444438017/5000000000) := imul_px (-6936549281/10000000000) (-3444438017/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-488678571/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-897521227/10000000000) := imul_px (-488678571/5000000000) (-897521227/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3063450719/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1555561983/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-488678571/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-897521227/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp108 rp109 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-302812051/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2376898837/5000000000) := imul_px (-302812051/625000000) (-2376898837/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (293042113/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3036302357/10000000000) := imul_nn (293042113/1000000000) (3036302357/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1781542097/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-410668427/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (488265997/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (213878113/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp110 rp111 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4650761339/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4729469533/10000000000) := imul_nn (4650761339/10000000000) (4729469533/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (620684697/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (677691259/5000000000) := imul_nn (620684697/5000000000) (677691259/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1434609621/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (123471833/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1597216691/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (54596307/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp112 rp113 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1070077151/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-52558183/125000000) := imul_px (-1070077151/2500000000) (-52558183/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-943267439/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-413330083/5000000000) := imul_px (-943267439/10000000000) (-413330083/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-705544681/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-223571763/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2251165943/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1333751741/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp114 rp115 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (221870599/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1822381917/5000000000) := imul_nn (221870599/625000000) (1822381917/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1673263477/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1552060091/10000000000) := imul_px (-1673263477/10000000000) (-1552060091/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1069420111/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2526905019/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (288951233/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1115443391/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp116 rp117 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-543242457/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-428313411/10000000000) := imul_px (-543242457/10000000000) (-428313411/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3571285883/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (455122317/1250000000) := imul_nn (3571285883/10000000000) (455122317/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (319119553/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (262323951/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4149188349/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4756421927/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp118 rp119 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-316714171/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1536972291/5000000000) := imul_px (-316714171/1000000000) (-1536972291/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-87339519/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-638624493/5000000000) := imul_px (-87339519/625000000) (-638624493/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-314308789/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-487676487/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (550351209/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3479172941/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (135369797/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (46057103/312500000) := imul_nn (135369797/1000000000) (46057103/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-363997753/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2815206361/10000000000) := imul_px (-363997753/1250000000) (-2815206361/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-8713839/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (249237161/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-160225979/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (33198329/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp122 rp123 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (701460799/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (36161417/125000000) := imul_nn (701460799/2500000000) (36161417/125000000) hp10 hc10 (by norm_num)
  have hi10 : (47595531/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1069995353/10000000000) := imul_nn (47595531/500000000) (1069995353/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2587997221/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1695693841/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (791684641/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1733961933/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-148837067/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-94407203/5000000000) := imul_px (-148837067/5000000000) (-94407203/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2835326519/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1449168473/5000000000) := imul_nn (2835326519/10000000000) (1449168473/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2290323087/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (800643319/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (90675279/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4632298879/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-267881623/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-324703929/1250000000) := imul_px (-267881623/1000000000) (-324703929/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (718871023/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (417164837/5000000000) := imul_nn (718871023/10000000000) (417164837/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-388493143/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (151235461/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4345882183/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5466628553/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp128 rp129 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1861061013/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-874477453/5000000000) := imul_px (-1861061013/10000000000) (-874477453/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1979231911/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1869400191/10000000000) := imul_px (-1979231911/10000000000) (-1869400191/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-562388539/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-572006531/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (73957821/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1798614181/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (618926441/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (731521037/10000000000) := imul_nn (618926441/10000000000) (731521037/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1243052923/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2407985671/10000000000) := imul_px (-1243052923/5000000000) (-2407985671/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-326125543/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-16499681/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-59727787/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1189242691/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp132 rp133 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2258097877/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (585520153/2500000000) := imul_nn (2258097877/10000000000) (585520153/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-56132977/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-196225943/2500000000) := imul_px (-56132977/625000000) (-196225943/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (313735081/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1929588587/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-508791603/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (404338919/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp134 rp135 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (123997907/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2079958669/10000000000) := imul_nn (123997907/625000000) (2079958669/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1160739449/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1273414581/10000000000) := imul_nn (1160739449/10000000000) (1273414581/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1305718337/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (501193407/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (143156243/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3355507/20000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp136 rp137 h1 h2
  have hx17r : (1999540317567011037/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80069442316398013971/2048000000000000000) := imul_nn (1999540317567011037/51200000000000000) (80069442316398013971/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1420197/1048576) (1465435/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1409/1024) (22619/1048576) (by norm_num) hx17
  have hc17r : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2147528007/10000000000) := cos_encl2 _ (1409/1024) (isub (1723815831/10000000000) (2147528007/10000000000) (imul_nn (967723359/5000000000) (12099357/62500000) pt45.1 hd17.1 (by norm_num)) (imul_px (-211630887/10000000000) (211630887/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852585319/10000000000) := sin_encl2 _ (1409/1024) (iadd (610423979/625000000) (9852585319/10000000000) (imul_nn (980854321/1000000000) (9810825773/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-20879773/5000000000) (20879773/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2147528007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9852585319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (391225739/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (498297653/10000000000) := imul_nn (391225739/10000000000) (498297653/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2216604053/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (457225249/2000000000) := imul_nn (2216604053/10000000000) (457225249/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (3002662413/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4507844909/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (294970037/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (792775949/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1091743689/5000000000) (-715478153/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32527359939/10000000000) (27349415399/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (6650837563/10000000000) (8471060101/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9248677531/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (61738934593/10000000000) := iadd (9248677531/2500000000) (61738934593/10000000000) (iadd (30343872561/10000000000) (13316968623/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41389238241/10000000000) (6220517821/1000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-480001063/2500000000) (-562286633/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (37682268901/10000000000) (7772829233/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1824832671/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (26442913561/10000000000) := isub (1824832671/5000000000) (26442913561/10000000000) (isub (42513811507/10000000000) (32062591231/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-120681463/5000000000) (-46610879/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (15277034281/5000000000) (157734897/50000000) hT hi17 (by norm_num)
  have hY := iadd (7578176409/2500000000) (7840133971/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1348181471/2500000000) (6876166979/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-692089/6250000) (-1056350369/10000000000) hM hi17 (by norm_num)
  have hYI := isub (6449076253/10000000000) (7983509379/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190674673319/1000000000) (-951246685981/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (538444519/1250000000) (3234214783/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-47506371101/5000000000) (-37215218769/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (477407321/5000000000) (73938233/500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-2351448189/250000000) (-36475836439/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (168522683/10000000000) (40290041/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-108976593733/2500000000) (-421707451909/10000000000) hw hi17 (by norm_num)
  have hZI := isub (6591812103/156250000) (21811434763/500000000) g3 g4 (by norm_num)
  have hPR2 : (20853373909/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (2889060971/625000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (345186027/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (25356751393/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20853373909/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (345186027/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (33/64) (67/128) (28261/2048) (1946435/8388608) (20853373909/10000000000) (345186027/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp138 rp139 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1379817517/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-428229513/625000000) := imul_px (-1379817517/2000000000) (-428229513/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-243019701/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-178534821/2000000000) := imul_px (-243019701/2500000000) (-178534821/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (620182483/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (196770487/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-243019701/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-178534821/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp140 rp141 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-480358677/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1178292691/2500000000) := imul_px (-480358677/1000000000) (-1178292691/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1452688581/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (602070731/2000000000) := imul_nn (1452688581/5000000000) (602070731/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-340534871/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-391210743/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (966649179/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (42353591/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp142 rp143 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4600663487/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (935704719/2000000000) := imul_nn (4600663487/10000000000) (935704719/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (613998701/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1340782311/10000000000) := imul_nn (613998701/5000000000) (1340782311/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (724497283/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3113680623/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (39516197/125000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3458461861/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp144 rp145 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4226826049/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-103802929/250000000) := imul_px (-4226826049/10000000000) (-103802929/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-931481291/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-163266197/2000000000) := imul_px (-931481291/10000000000) (-163266197/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1328836917/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1038436537/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2229814469/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (660532719/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3500583687/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (179704957/500000000) := imul_nn (3500583687/10000000000) (179704957/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1650003977/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-306097127/2000000000) := imul_px (-1650003977/10000000000) (-306097127/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (217174677/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2555662603/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (144952623/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1111645241/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp148 rp149 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-267523127/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-210925627/5000000000) := imul_px (-267523127/5000000000) (-210925627/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1758702147/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (717209011/2000000000) := imul_nn (1758702147/5000000000) (717209011/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (409175129/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2133811349/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2048607393/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (587211287/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp150 rp151 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-389513149/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-189025613/625000000) := imul_px (-389513149/1250000000) (-189025613/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1374913551/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-314166721/2500000000) := imul_px (-1374913551/10000000000) (-314166721/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-369851169/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-890598459/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (544460247/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (860255853/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp152 rp153 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1330658821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (14487437/100000000) := imul_nn (1330658821/10000000000) (14487437/100000000) hp9 hc9 (by norm_num)
  have hi9 : (-715605489/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-345911649/1250000000) := imul_px (-715605489/2500000000) (-345911649/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-29749171/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (558145241/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-140120721/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (33686511/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp154 rp155 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (137790999/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (710334571/2500000000) := imul_nn (137790999/500000000) (710334571/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (934939739/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (210183879/2000000000) := imul_nn (934939739/10000000000) (210183879/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (20856593/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (135979341/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (397409509/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (344929923/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp156 rp157 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-73037381/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7412407/400000000) := imul_px (-73037381/2500000000) (-7412407/400000000) hp11 hc11 (by norm_num)
  have hi11 : (2782705327/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (355568247/1250000000) := imul_nn (2782705327/10000000000) (355568247/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2314924601/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (64283467/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (715504869/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4569195591/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp158 rp159 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-328414141/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1273844553/5000000000) := imul_px (-328414141/1250000000) (-1273844553/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (44065621/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (204572199/2500000000) := imul_nn (44065621/625000000) (204572199/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-312388527/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (166621061/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4282574281/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5387484387/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp160 rp161 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1824139253/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-857128497/5000000000) := imul_px (-1824139253/10000000000) (-857128497/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-484991437/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-916156369/5000000000) := imul_px (-484991437/2500000000) (-916156369/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-106826389/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4191091/40000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2342608533/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3555171649/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (606296251/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (716593157/10000000000) := imul_nn (606296251/10000000000) (716593157/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-380527/1562500) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-18428491/78125000) := imul_px (-380527/1562500) (-18428491/78125000) hp14 hs14 (by norm_num)
  have hS14 : (-1530231529/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-331179593/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-92764267/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1196324801/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp164 rp165 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2210825899/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2293050443/10000000000) := imul_nn (2210825899/10000000000) (2293050443/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-6869733/78125000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-96059033/1250000000) := imul_px (-6869733/78125000) (-96059033/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (68059437/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (39237417/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-972090091/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (427852537/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp166 rp167 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (485363503/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1017694703/5000000000) := imul_nn (485363503/2500000000) (1017694703/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (227173417/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1246127909/10000000000) := imul_nn (227173417/2000000000) (1246127909/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1311024191/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (124914383/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (81888497/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (836990223/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1904944341/10000000000) (-1229085179/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2257531513/10000000000) (23099785833/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (485363503/156250000) (1017694703/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (7853962841/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (1088738623/200000000) := iadd (7853962841/2500000000) (1088738623/200000000) (iadd (88146793/2500000000) (10935350327/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18071393023/5000000000) (55159459031/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-797756307/10000000000) (-15354093/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (227173417/125000000) (1246127909/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (16281509967/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (18891670989/5000000000) := isub (16281509967/10000000000) (18891670989/5000000000) (isub (36219556511/10000000000) (27978607669/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-121248783/1250000000) (-113757071/1250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3914249/2500000) (17195713299/10000000000) hT hi16 (by norm_num)
  have hY := iadd (1835875717/1250000000) (16285656731/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6690337739/2500000000) (3510872803/1250000000) hT hr16 (by norm_num)
  have v2 := imul_py (-74232229/1250000000) (-8319339/156250000) hM hi16 (by norm_num)
  have hYI := isub (6823447163/2500000000) (448138129/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1906743071081/10000000000) (-1902489709853/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1615333557/2500000000) (4312286377/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-77619292937/2000000000) (-184679813999/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (733921687/10000000000) (537366041/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-193681271499/5000000000) (-92071223979/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (50177533/400000000) (877718201/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-237604575617/10000000000) (-216097544097/10000000000) hw hi16 (by norm_num)
  have hZI := isub (108675991211/5000000000) (239360012019/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21255509753/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (45175277783/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1536565707/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (12691557191/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21255509753/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1536565707/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (67/128) (17/32) (28261/2048) (3930417/16777216) (21255509753/10000000000) (1536565707/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c29
end EM

#print axioms EM.RB2_G4x_c29.tile0
#print axioms EM.RB2_G4x_c29.tile1
#print axioms EM.RB2_G4x_c29.tile2
#print axioms EM.RB2_G4x_c29.tile3
#print axioms EM.RB2_G4x_c29.tile4
#print axioms EM.RB2_G4x_c29.tile5
