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
namespace RB2_G4x_c31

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

theorem rp1 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1698594719/2000000000) ≤ Real.cos (5295/2048) ∧ Real.cos (5295/2048) ≤ (-4246486797/5000000000)) ∧ ((1319786903/2500000000) ≤ Real.sin (5295/2048) ∧ Real.sin (5295/2048) ≤ (5279147613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1927531373/2000000000) ≤ Real.cos (553/2048) ∧ Real.cos (553/2048) ≤ (4818828433/5000000000)) ∧ ((1333751301/5000000000) ≤ Real.sin (553/2048) ∧ Real.sin (553/2048) ≤ (2667502603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9789437073/10000000000) ≤ Real.cos (6855/2048) ∧ Real.cos (6855/2048) ≤ (-611839817/625000000)) ∧ ((-2041303949/10000000000) ≤ Real.sin (6855/2048) ∧ Real.sin (6855/2048) ≤ (-510325987/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9125299013/10000000000) ≤ Real.cos (12005/2048) ∧ Real.cos (12005/2048) ≤ (4562649507/5000000000)) ∧ ((-409009999/1000000000) ≤ Real.sin (12005/2048) ∧ Real.sin (12005/2048) ≤ (-4090099989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1333947077/10000000000) ≤ Real.cos (3491/2048) ∧ Real.cos (3491/2048) ≤ (-333486769/2500000000)) ∧ ((9910629909/10000000000) ≤ Real.sin (3491/2048) ∧ Real.sin (3491/2048) ≤ (991062991/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((166138649/625000000) ≤ Real.cos (5101/1024) ∧ Real.cos (5101/1024) ≤ (531643677/2000000000)) ∧ ((-9640221731/10000000000) ≤ Real.sin (5101/1024) ∧ Real.sin (5101/1024) ≤ (-964022173/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4695888771/5000000000) ≤ Real.cos (6075/1024) ∧ Real.cos (6075/1024) ≤ (9391777543/10000000000)) ∧ ((-3434314283/10000000000) ≤ Real.sin (6075/1024) ∧ Real.sin (6075/1024) ≤ (-1717157141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((9579529611/10000000000) ≤ Real.cos (149/512) ∧ Real.cos (149/512) ≤ (2394882403/2500000000)) ∧ ((1434626469/5000000000) ≤ Real.sin (149/512) ∧ Real.sin (149/512) ≤ (2869252939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((2308428139/2500000000) ≤ Real.cos (12061/2048) ∧ Real.cos (12061/2048) ≤ (9233712557/10000000000)) ∧ ((-1919541119/5000000000) ≤ Real.sin (12061/2048) ∧ Real.sin (12061/2048) ≤ (-3839082237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-407125357/2500000000) ≤ Real.cos (111/64) ∧ Real.cos (111/64) ≤ (-1628501427/10000000000)) ∧ ((9866508151/10000000000) ≤ Real.sin (111/64) ∧ Real.sin (111/64) ≤ (1233313519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((4721362647/10000000000) ≤ Real.cos (5329/1024) ∧ Real.cos (5329/1024) ≤ (590170331/1250000000)) ∧ ((-8815255797/10000000000) ≤ Real.sin (5329/1024) ∧ Real.sin (5329/1024) ≤ (-2203813949/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((9303286669/10000000000) ≤ Real.cos (769/2048) ∧ Real.cos (769/2048) ≤ (930328667/1000000000)) ∧ ((916817087/2500000000) ≤ Real.sin (769/2048) ∧ Real.sin (769/2048) ≤ (3667268349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-9692759817/10000000000) ≤ Real.cos (5925/2048) ∧ Real.cos (5925/2048) ≤ (-1211594977/1250000000)) ∧ ((1229878769/5000000000) ≤ Real.sin (5925/2048) ∧ Real.sin (5925/2048) ≤ (2459757539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-6551205031/10000000000) ≤ Real.cos (2047/512) ∧ Real.cos (2047/512) ≤ (-655120503/1000000000)) ∧ ((-151104881/200000000) ≤ Real.sin (2047/512) ∧ Real.sin (2047/512) ≤ (-7555244049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((4762349949/5000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (9524699899/10000000000)) ∧ ((-761581079/2500000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-609264863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((8356160707/10000000000) ≤ Real.cos (1191/2048) ∧ Real.cos (1191/2048) ≤ (2089040177/2500000000)) ∧ ((1373284799/2500000000) ≤ Real.sin (1191/2048) ∧ Real.sin (1191/2048) ≤ (5493139197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((189085131/1250000000) ≤ Real.cos (1453/1024) ∧ Real.cos (1453/1024) ≤ (1512681049/10000000000)) ∧ ((247123193/250000000) ≤ Real.sin (1453/1024) ∧ Real.sin (1453/1024) ≤ (9884927721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 36 64 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 35 64 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 36 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 35 64 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((1935897119/10000000000) ≤ Real.cos (1409/1024) ∧ Real.cos (1409/1024) ≤ (12099357/62500000)) ∧ ((2452706443/2500000000) ≤ Real.sin (1409/1024) ∧ Real.sin (1409/1024) ≤ (9810825773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 36 64 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 35 64 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-5590720467/10000000000) ≤ Real.cos (277/128) ∧ Real.cos (277/128) ≤ (-2795360233/5000000000)) ∧ ((4145595393/5000000000) ≤ Real.sin (277/128) ∧ Real.sin (277/128) ≤ (8291190787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 36 64 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 35 64 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((-973225807/1000000000) ≤ Real.cos (5959/2048) ∧ Real.cos (5959/2048) ≤ (-9732258069/10000000000)) ∧ ((229851101/1000000000) ≤ Real.sin (5959/2048) ∧ Real.sin (5959/2048) ≤ (2298511011/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 36 64 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 35 64 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3430914313/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-136293381/200000000) := imul_px (-3430914313/5000000000) (-136293381/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-966829031/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-887853127/10000000000) := imul_px (-966829031/10000000000) (-887853127/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1569085687/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (63706619/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-966829031/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-887853127/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2381267187/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4672890817/10000000000) := imul_px (-2381267187/5000000000) (-4672890817/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (115221883/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2984626581/10000000000) := imul_nn (115221883/400000000) (2984626581/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1624363/10000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1487559867/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (478429511/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1048386727/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4551105141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (903931/1953125) := imul_nn (4551105141/10000000000) (903931/1953125) hp4 hc4 (by norm_num)
  have hi4 : (242953883/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (10362027/78125000) := imul_nn (242953883/2000000000) (10362027/78125000) hp4 hs4 (by norm_num)
  have hS4 : (2926742141/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3140566853/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3128487459/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (342311291/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4174011571/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4100236689/10000000000) := imul_px (-4174011571/10000000000) (-4100236689/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-919842369/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-32245239/400000000) := imul_px (-919842369/10000000000) (-32245239/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-124726943/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-239917459/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (220864509/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (523396387/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (862980793/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3544139301/10000000000) := imul_nn (862980793/2500000000) (3544139301/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1627068067/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-301842167/2000000000) := imul_px (-1627068067/10000000000) (-301842167/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1102326871/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (516893893/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (581577023/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (11077711/100000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-263486889/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-415486589/10000000000) := imul_px (-263486889/5000000000) (-415486589/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3464335583/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (110373151/312500000) := imul_nn (3464335583/10000000000) (110373151/312500000) hp7 hs7 (by norm_num)
  have hS7 : (419419991/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (542245719/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2022956303/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1159927983/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3065891069/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-743918311/2500000000) := imul_px (-3065891069/10000000000) (-743918311/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1352757663/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-618208223/5000000000) := imul_px (-1352757663/10000000000) (-618208223/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-277642221/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-12604537/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2693154943/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1701647743/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (81750759/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1424086951/10000000000) := imul_nn (81750759/625000000) (1424086951/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2813705251/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-108807849/400000000) := imul_px (-2813705251/10000000000) (-108807849/400000000) hp9 hs9 (by norm_num)
  have hS9 : (-80198961/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (617396583/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-30137577/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (683099261/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (676672327/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (43604411/156250000) := imul_nn (676672327/2500000000) (43604411/156250000) hp10 hc10 (by norm_num)
  have hi10 : (459135831/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (516091691/5000000000) := imul_nn (459135831/5000000000) (516091691/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2626490347/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3408078887/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (398860677/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1715282643/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-286727489/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-90935487/5000000000) := imul_px (-286727489/10000000000) (-90935487/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (170691291/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1395876867/5000000000) := imul_nn (170691291/625000000) (1395876867/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1169881429/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3226207913/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (352878201/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4507036377/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1288400097/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2498707001/10000000000) := imul_px (-1288400097/5000000000) (-2498707001/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (691494581/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (802556309/10000000000) := imul_nn (691494581/10000000000) (802556309/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-29629667/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (45468807/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4220276591/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2654796343/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-223493723/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-840123611/5000000000) := imul_px (-223493723/1250000000) (-840123611/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-950739187/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-897980407/5000000000) := imul_px (-950739187/5000000000) (-897980407/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-25312339/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-95274631/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2318798217/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (27450249/78125000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (593923913/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (350984969/5000000000) := imul_nn (593923913/10000000000) (350984969/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2385675159/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2310711221/10000000000) := imul_px (-2385675159/10000000000) (-2310711221/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1431063207/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-62694093/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-33438471/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1202920651/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1082271853/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (561261703/2500000000) := imul_nn (1082271853/5000000000) (561261703/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-860917667/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-940481/12500000) := imul_px (-860917667/10000000000) (-940481/12500000) hp15 hs15 (by norm_num)
  have hS15 : (733480499/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (49856761/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-927794609/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (450535851/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (949926313/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1991775069/10000000000) := imul_nn (949926313/5000000000) (1991775069/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1111527779/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1219425873/10000000000) := imul_nn (1111527779/10000000000) (1219425873/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (4213333/16000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3986045509/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (18373317/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (417490431/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1868458833/10000000000) (-1213801987/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2532611029/10000000000) (2880541277/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (949926313/312500000) (1991775069/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (7765448553/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (53698929333/10000000000) := iadd (7765448553/2500000000) (53698929333/10000000000) (iadd (166038049/2500000000) (21830528229/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9074584243/2500000000) (55004703189/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-782794559/10000000000) (-21172377/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (1111527779/625000000) (1219425873/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (527256641/312500000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (9500763321/2500000000) := isub (527256641/312500000) (9500763321/2500000000) (isub (454787831/125000000) (13946874437/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-233411141/2500000000) (-875713319/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (15321498633/10000000000) (262925679/156250000) hT hi16 (by norm_num)
  have hY := iadd (14387854069/10000000000) (15951530137/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3273488747/1250000000) (6871283597/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-285802939/5000000000) (-102468967/2000000000) hM hi16 (by norm_num)
  have hYI := isub (26700254811/10000000000) (14028370133/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-476684547067/2500000000) (-11890530169/62500000) hm hsq (by norm_num)
  have hwi := imul_nn (538444519/625000000) (10780715943/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-379779358651/10000000000) (-361444079457/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (14962401/156250000) (328657099/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-378821764987/10000000000) (-360129451061/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1636744373/10000000000) (17178209/80000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-116256293991/5000000000) (-105733236719/5000000000) hw hi16 (by norm_num)
  have hZI := isub (213103217811/10000000000) (234659864107/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21112999117/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (1785173123/400000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3953754971/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (808597271/312500000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21112999117/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3953754971/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (69/128) (28261/2048) (961549/4194304) (21112999117/10000000000) (3953754971/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6824770633/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6777865969/10000000000) := imul_px (-6824770633/10000000000) (-6777865969/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-480803787/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-110382277/1250000000) := imul_px (-480803787/5000000000) (-110382277/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3175229367/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3222134031/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-480803787/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-110382277/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-188873303/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2316477909/5000000000) := imul_px (-188873303/400000000) (-2316477909/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (713982407/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2959119223/10000000000) := imul_nn (713982407/2500000000) (2959119223/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-193325401/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1410821787/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (947161027/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2076061007/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2251040287/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4578272571/10000000000) := imul_nn (2251040287/5000000000) (4578272571/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (600841951/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1312052137/10000000000) := imul_nn (600841951/5000000000) (1312052137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1477738683/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (98982837/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (774001489/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (423514143/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4121857567/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1012250979/2500000000) := imul_px (-4121857567/10000000000) (-1012250979/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-454174499/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-398029153/5000000000) := imul_px (-454174499/5000000000) (-398029153/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1166380201/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-220388283/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1093828479/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1296027419/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (340393939/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3494873371/10000000000) := imul_nn (340393939/1000000000) (3494873371/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-802225361/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-372057977/2500000000) := imul_px (-802225361/5000000000) (-372057977/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2237559189/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2613320239/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (145801559/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (110382293/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-519023087/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-204609/5000000) := imul_px (-519023087/10000000000) (-204609/5000000) hp7 hc7 (by norm_num)
  have hi7 : (85301699/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1739326423/5000000000) := imul_nn (85301699/250000000) (1739326423/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (859268051/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2204102239/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (998818549/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4475074/9765625) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-377060763/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2927721833/10000000000) := imul_px (-377060763/1250000000) (-2927721833/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-665479399/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-304123061/2500000000) := imul_px (-665479399/5000000000) (-304123061/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-648975001/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-361809797/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1332157699/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (841495883/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1285750549/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (139985023/1000000000) := imul_nn (1285750549/10000000000) (139985023/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-553163687/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2673900089/10000000000) := imul_px (-553163687/2000000000) (-2673900089/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-12199453/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (169057659/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-101503037/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (692083443/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2658433877/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1370465079/5000000000) := imul_nn (2658433877/10000000000) (1370465079/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (22547513/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (253445417/2500000000) := imul_nn (22547513/250000000) (253445417/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (330779303/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1708580397/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (800397483/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1705865111/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-281406073/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-178495579/10000000000) := imul_px (-281406073/10000000000) (-178495579/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2680374123/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2739941187/10000000000) := imul_nn (2680374123/10000000000) (2739941187/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2364828351/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (647733043/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1740385803/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2222903149/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2527258453/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1225333179/5000000000) := imul_px (-2527258453/10000000000) (-1225333179/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (678199767/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (157425261/2000000000) := imul_nn (678199767/10000000000) (157425261/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-81215051/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (787998857/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4158971373/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5232932603/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-876239017/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-51466013/312500000) := imul_px (-876239017/5000000000) (-51466013/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-465938573/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-88016517/500000000) := imul_px (-465938573/2500000000) (-88016517/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-239363517/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-858913559/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2295217081/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3472602263/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (581803847/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (687645259/10000000000) := imul_nn (581803847/10000000000) (687645259/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-58424803/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1131778539/5000000000) := imul_px (-58424803/250000000) (-1131778539/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1333104289/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1712683/100000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-41775039/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (241809037/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp71 rp72 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2119230193/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2198048287/10000000000) := imul_nn (2119230193/10000000000) (2198048287/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-421447471/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-184158511/2500000000) := imul_px (-421447471/5000000000) (-184158511/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (49132869/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2026779987/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-884669981/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (472411141/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-934218901/10000000000) (-3562133/100000000) hM hS15 (by norm_num)
  have e2 := imul_px (-12207840983/10000000000) (6518950809/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (6357690579/2000000000) (6594144861/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (18646393011/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (19566730907/5000000000) := iadd (18646393011/10000000000) (19566730907/5000000000) (iadd (-3285514971/2500000000) (6162737509/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10836100717/10000000000) (27968178327/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-217752011/10000000000) (40777757/1000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1264342413/1000000000) (-552475533/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (21477833807/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (10207338617/2500000000) := isub (21477833807/10000000000) (10207338617/2500000000) (isub (10428323147/10000000000) (14092965169/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1013162883/10000000000) (-960276181/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-5815687001/5000000000) (-5076948013/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-2528907377/2000000000) (-11114172207/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29211849779/10000000000) (30331563789/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (333787301/10000000000) (12141309/312500000) hM hi15 (by norm_num)
  have hYI := isub (28823327891/10000000000) (3749722061/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1906732084753/10000000000) (-76099148941/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (538444519/500000000) (12936859131/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-209554459633/5000000000) (-403179035243/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1090441313/10000000000) (-793273127/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-420199360579/10000000000) (-40397230837/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2282175763/10000000000) (1421792053/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (140143059573/10000000000) (160717482999/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-39608826809/2500000000) (-137299475467/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21869038221/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (8642287931/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5598749411/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (1282745783/500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21869038221/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5598749411/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (69/128) (35/64) (28261/2048) (974257/4194304) (21869038221/10000000000) (5598749411/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-856471943/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3402008247/5000000000) := imul_px (-856471943/1250000000) (-3402008247/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1039911311/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-96157379/1000000000) := imul_px (-1039911311/10000000000) (-96157379/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (393528057/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1597991753/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1039911311/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-96157379/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-601254017/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4721448589/10000000000) := imul_px (-601254017/1250000000) (-4721448589/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1400949293/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2905837733/10000000000) := imul_nn (1400949293/5000000000) (2905837733/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-5193149/31250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1525465083/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (70479491/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1944263943/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4522541503/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4601339567/10000000000) := imul_nn (4522541503/10000000000) (4601339567/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (655281431/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (711347013/5000000000) := imul_nn (655281431/5000000000) (711347013/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2860733823/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (768968621/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3072550137/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3366957969/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1038196801/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1019223751/2500000000) := imul_px (-1038196801/2500000000) (-1019223751/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1020718947/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-453359659/5000000000) := imul_px (-1020718947/10000000000) (-453359659/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1292053381/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-25025513/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (205183119/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2460238651/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt77.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3494533861/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (89615609/250000000) := imul_nn (3494533861/10000000000) (89615609/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-47832869/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1413195621/10000000000) := imul_px (-47832869/312500000) (-1413195621/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (13765503/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (4036881/15625000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (260589691/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (104704303/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-78931567/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-518937193/10000000000) := imul_px (-78931567/1250000000) (-518937193/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (430919069/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (703560269/2000000000) := imul_nn (430919069/1250000000) (703560269/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (196378493/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2064666647/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1984265967/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (7303751/16000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3025439571/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1466159653/5000000000) := imul_px (-3025439571/10000000000) (-1466159653/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1447282397/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-83086313/625000000) := imul_px (-1447282397/10000000000) (-83086313/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-1454411627/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-867652659/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2521249537/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3235463367/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1399245847/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1515029199/10000000000) := imul_nn (1399245847/10000000000) (1515029199/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1383946401/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2672314759/10000000000) := imul_px (-1383946401/5000000000) (-2672314759/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-2758289/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (32368827/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-49328653/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8799197/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (266988293/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (551327903/2000000000) := imul_nn (266988293/1000000000) (551327903/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (506297587/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (8806347/78125000) := imul_nn (506297587/5000000000) (8806347/78125000) hp10 hs10 (by norm_num)
  have hS10 : (52294343/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (680803211/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (765951909/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (26411891/156250000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt82.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt82.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt82.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt82.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-387362923/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3505499/125000000) := imul_px (-387362923/10000000000) (-3505499/125000000) hp11 hc11 (by norm_num)
  have hi11 : (2719075237/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (278326979/1000000000) := imul_nn (2719075237/10000000000) (278326979/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2227354227/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (624715227/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1742513573/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2236815407/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt83.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt83.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt83.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt83.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2601476247/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-505306759/2000000000) := imul_px (-2601476247/10000000000) (-505306759/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (596065377/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (353083783/5000000000) := imul_nn (596065377/10000000000) (353083783/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-18706101/500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (29852117/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4081092523/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (258989919/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt84.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-6697657/39062500) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-803304301/5000000000) := imul_px (-6697657/39062500) (-803304301/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-491656851/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1863377187/10000000000) := imul_px (-491656851/2500000000) (-1863377187/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-522180553/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-504783131/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2114465119/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3316421193/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt85.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt85.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt85.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt85.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (685654671/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (158980913/2000000000) := imul_nn (685654671/10000000000) (158980913/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2359892997/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2281654929/10000000000) := imul_px (-2359892997/10000000000) (-2281654929/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1403067541/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-214661697/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-122713939/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (129345783/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt86.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt86.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt86.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt86.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (219729707/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2274658491/10000000000) := imul_nn (219729707/1000000000) (2274658491/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-769464903/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-661697489/10000000000) := imul_px (-769464903/10000000000) (-661697489/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (794229529/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1029998397/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1014892781/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (14922751/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1848124677/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1942294537/10000000000) := imul_nn (1848124677/10000000000) (1942294537/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (74524859/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1299825783/10000000000) := imul_nn (74524859/625000000) (1299825783/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1321177103/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4002291331/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (177504963/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (836447279/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp89 rp90 h1 h2
  have hx17r : (20017360579086538759/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20039317982515946103/512000000000000000) := imul_nn (20017360579086538759/512000000000000000) (20039317982515946103/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (732583/524288) (755289/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1453/1024) (11353/524288) (by norm_num) hx17
  have hc17r : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (34534611/200000000) := cos_encl2 _ (1453/1024) (isub (1298276897/10000000000) (34534611/200000000) (imul_nn (756163199/5000000000) (1512681049/10000000000) pt88.1 hd17.1 (by norm_num)) (imul_px (-214049501/10000000000) (214049501/10000000000) pt88.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239710439/1250000000) := sin_encl2 _ (1453/1024) (iadd (9849854401/10000000000) (1239710439/1250000000) (imul_nn (617663137/625000000) (9884927721/10000000000) pt88.2 hd17.1 (by norm_num)) (imul_px (-32755791/10000000000) (32755791/10000000000) pt88.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (34534611/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1239710439/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (70472247/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (383308869/10000000000) := imul_nn (70472247/2500000000) (383308869/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2138654319/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (550395087/2500000000) := imul_nn (2138654319/10000000000) (550395087/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (1462121597/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (21928001/50000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1158079641/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1937237453/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1027875047/5000000000) (-1347893347/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (31961414779/10000000000) (53523751973/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (1198028199/2500000000) (6516250773/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (34697777481/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (58692109399/10000000000) := iadd (34697777481/10000000000) (58692109399/10000000000) (iadd (5981132937/2000000000) (26087929313/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20176278541/5000000000) (15146167097/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1816160113/10000000000) (-1067604669/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (36357123423/10000000000) (9356716479/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (798659167/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (13021852539/5000000000) := isub (798659167/2000000000) (13021852539/5000000000) (isub (41420161751/10000000000) (62400828501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-179676033/10000000000) (-25986641/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (29511967631/10000000000) (30413628519/10000000000) hT hi17 (by norm_num)
  have hY := iadd (14666145799/5000000000) (15141847657/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (486234417/1250000000) (1323800601/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1031990789/10000000000) (-39431439/400000000) hM hi17 (by norm_num)
  have hYI := isub (4875661311/10000000000) (6327193193/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955459003449/5000000000) (-953330031633/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8624572753/10000000000) (168633461/156250000) hT h2s (by norm_num)
  have g1 := imul_py (-36623590999/5000000000) (-53746647569/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (230562247/1250000000) (2376064729/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-35701342011/5000000000) (-1284264571/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (30389651/1250000000) (51710961/1250000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-420703953063/10000000000) (-101942169479/2500000000) hw hi17 (by norm_num)
  have hZI := isub (102002948781/2500000000) (421117640751/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19205916667/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (21887073509/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2829757057/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (3208772073/1250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19205916667/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2829757057/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (17/32) (69/128) (7073/512) (465537/2097152) (19205916667/10000000000) (2829757057/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp45 rp46 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1703692961/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6767270943/10000000000) := imul_px (-1703692961/2500000000) (-6767270943/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-517147583/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-478190373/5000000000) := imul_px (-517147583/5000000000) (-478190373/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (796307039/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3232729057/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-517147583/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-478190373/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-476892441/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4681098611/10000000000) := imul_px (-476892441/1000000000) (-4681098611/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2777953277/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2881003723/10000000000) := imul_nn (2777953277/10000000000) (2881003723/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-791848127/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-724184777/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1743658111/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1924622977/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4473824623/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4551773969/10000000000) := imul_nn (4473824623/10000000000) (4551773969/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (64822273/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (56294751/400000000) := imul_nn (64822273/500000000) (56294751/400000000) hp4 hs4 (by norm_num)
  have hS4 : (2890128369/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (620680883/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3040103571/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (416498969/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp51 rp52 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4100898397/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4025953887/10000000000) := imul_px (-4100898397/10000000000) (-4025953887/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-100796513/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-895389791/10000000000) := imul_px (-100796513/1000000000) (-895389791/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-302692507/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-28829671/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2032138441/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2436601961/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp53 rp54 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt77.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (689191553/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (176739783/500000000) := imul_nn (689191553/2000000000) (176739783/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-754687357/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-696775681/5000000000) := imul_px (-754687357/5000000000) (-696775681/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2235187737/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (653061547/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (522763727/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1043050599/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-621925527/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-511107809/10000000000) := imul_px (-621925527/10000000000) (-511107809/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1697670579/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3464726687/10000000000) := imul_nn (1697670579/5000000000) (3464726687/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (161326221/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2101138379/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (783620977/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2253888643/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp57 rp58 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2976686457/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-72126663/250000000) := imul_px (-2976686457/10000000000) (-72126663/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-355990081/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-326989683/2500000000) := imul_px (-355990081/2500000000) (-326989683/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1363424247/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-783928141/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2494144561/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1599909277/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp59 rp60 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (343857877/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (18615559/125000000) := imul_nn (343857877/2500000000) (18615559/125000000) hp9 hc9 (by norm_num)
  have hi9 : (-108831427/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1313416769/5000000000) := imul_px (-108831427/400000000) (-1313416769/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (12007261/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (705316579/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-113320557/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (71623127/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (262228369/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1353747141/5000000000) := imul_nn (262228369/1000000000) (1353747141/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (248635603/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1107116529/10000000000) := imul_nn (248635603/2500000000) (1107116529/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2634290951/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3412810861/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (383950649/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (336020309/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp63 rp64 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt82.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt82.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt82.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt82.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1900869/50000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-68808789/2500000000) := imul_px (-1900869/50000000) (-68808789/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1334305573/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2731614697/10000000000) := imul_nn (1334305573/5000000000) (2731614697/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2254117151/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (627515141/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (859128111/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2205858121/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp65 rp66 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt83.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt83.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt83.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt83.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1275730041/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-619489537/2500000000) := imul_px (-1275730041/5000000000) (-619489537/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (73075663/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (692590739/10000000000) := imul_nn (73075663/1250000000) (692590739/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-297342931/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (659617557/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1005279437/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5104306981/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp67 rp68 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt84.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-33611673/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1574734729/10000000000) := imul_px (-33611673/200000000) (-1574734729/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-240951351/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-228301153/1250000000) := imul_px (-240951351/1250000000) (-228301153/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1977926581/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-228779293/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (104675347/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3277897757/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp69 rp70 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt85.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt85.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt85.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt85.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (671662677/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (389341713/5000000000) := imul_nn (671662677/10000000000) (389341713/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2311736079/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-558773433/2500000000) := imul_px (-2311736079/10000000000) (-558773433/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-40820747/312500000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-68216873/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-218229139/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (41712161/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp71 rp72 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt86.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt86.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt86.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt86.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (537824471/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (445408013/2000000000) := imul_nn (537824471/2500000000) (445408013/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-753356679/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-323922611/5000000000) := imul_px (-753356679/10000000000) (-323922611/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (42251699/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2090606319/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-485792909/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (394958803/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (361704629/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (380135039/2000000000) := imul_nn (361704629/2000000000) (380135039/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1166847099/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (635986607/5000000000) := imul_nn (1166847099/10000000000) (635986607/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (21228457/80000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1995640757/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (195261281/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1666932017/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (20017360579086538759/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20039317982515946103/512000000000000000) := imul_nn (20017360579086538759/512000000000000000) (20039317982515946103/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (732583/524288) (755289/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1453/1024) (11353/524288) (by norm_num) hx17
  have hc17r : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (34534611/200000000) := cos_encl2 _ (1453/1024) (isub (1298276897/10000000000) (34534611/200000000) (imul_nn (756163199/5000000000) (1512681049/10000000000) pt88.1 hd17.1 (by norm_num)) (imul_px (-214049501/10000000000) (214049501/10000000000) pt88.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239710439/1250000000) := sin_encl2 _ (1453/1024) (iadd (9849854401/10000000000) (1239710439/1250000000) (imul_nn (617663137/625000000) (9884927721/10000000000) pt88.2 hd17.1 (by norm_num)) (imul_px (-32755791/10000000000) (32755791/10000000000) pt88.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (34534611/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1239710439/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (275718131/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (374917707/10000000000) := imul_nn (275718131/10000000000) (374917707/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (41836737/200000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (8411659/39062500) := imul_nn (41836737/200000000) (8411659/39062500) hp17 hs17 (by norm_num)
  have hS17 : (366159407/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4366199221/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2287098131/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3820316721/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1006272477/5000000000) (-26546557/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (31560390761/10000000000) (10555117253/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (4687208227/10000000000) (6373601019/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (17117527017/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (28910929717/5000000000) := iadd (17117527017/5000000000) (28910929717/5000000000) (iadd (29547845807/10000000000) (10289651683/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20210998049/5000000000) (60316654473/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1760927239/10000000000) (-51817067/500000000) hM hI17 (by norm_num)
  have f3 := icmul (711224529/200000000) (142998203/39062500) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (485079747/1000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (13258177631/5000000000) := isub (485079747/1000000000) (13258177631/5000000000) (isub (20729168719/5000000000) (3879848857/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-172813631/10000000000) (-62467389/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (28865918563/10000000000) (14873916027/5000000000) hT hi17 (by norm_num)
  have hY := iadd (7173276233/2500000000) (7405724319/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (59448777/156250000) (517928309/1000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-496287881/5000000000) (-236965893/2500000000) hM hi17 (by norm_num)
  have hYI := isub (47525853/100000000) (1542964713/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910911903383/10000000000) (-1906653959751/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5390357971/5000000000) (2590209961/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7164347091/1000000000) (-821404791/156250000) hw hr17 (by norm_num)
  have g2 := imul_nn (2255149887/10000000000) (348607407/1250000000) hwi hi17 (by norm_num)
  have hZ := iadd (-69388321023/10000000000) (-6222630921/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (59448777/2000000000) (48555779/1000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-51436605793/1250000000) (-9971022533/250000000) hw hi17 (by norm_num)
  have hZI := isub (79827629041/2000000000) (205989202067/5000000000) g3 g4 (by norm_num)
  have hPR2 : (19083466567/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (21615641113/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3721427579/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13079782297/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19083466567/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3721427579/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (69/128) (35/64) (7073/512) (1821383/8388608) (19083466567/10000000000) (3721427579/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp95 rp96 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3393956507/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6704854729/10000000000) := imul_px (-3393956507/5000000000) (-6704854729/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-956414349/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-54596619/625000000) := imul_px (-956414349/10000000000) (-54596619/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1606043493/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3295145271/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-956414349/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-54596619/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4681479337/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-910821213/2000000000) := imul_px (-4681479337/10000000000) (-910821213/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (56146473/200000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (91682197/312500000) := imul_nn (56146473/200000000) (91682197/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-1469392351/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-629480397/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1850909301/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (5150711/25000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp99 rp100 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2202805219/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4528955387/10000000000) := imul_nn (2202805219/5000000000) (4528955387/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (587967169/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (648959351/5000000000) := imul_nn (587967169/5000000000) (648959351/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2936218087/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3269994593/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3026843639/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1679101551/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp101 rp102 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4070354677/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1974225603/5000000000) := imul_px (-4070354677/10000000000) (-1974225603/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-224249779/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-194072261/2500000000) := imul_px (-224249779/2500000000) (-194072261/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-113413659/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-678456613/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2129844523/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1290957029/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp103 rp104 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (827490913/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1723146297/5000000000) := imul_nn (827490913/2500000000) (1723146297/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-791073961/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-723572449/5000000000) := imul_px (-791073961/5000000000) (-723572449/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1087913531/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2767835981/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (547696601/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (28369229/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp105 rp106 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-255596207/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-198481521/5000000000) := imul_px (-255596207/5000000000) (-198481521/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1654942937/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3426169259/10000000000) := imul_nn (1654942937/5000000000) (3426169259/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (208079331/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2370872939/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (154303299/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4560938419/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp107 rp108 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2967877059/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-354265687/1250000000) := imul_px (-2967877059/10000000000) (-354265687/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-327377779/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-235520441/2000000000) := imul_px (-327377779/2500000000) (-235520441/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1303242411/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-463252557/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2548071359/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1691668107/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp109 rp110 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1242357627/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (344006407/2500000000) := imul_nn (1242357627/10000000000) (344006407/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2718745883/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2583658373/10000000000) := imul_px (-2718745883/10000000000) (-2583658373/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-3805299/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (912773071/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-42668631/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (799677841/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp111 rp112 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (160280563/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (673016081/2500000000) := imul_nn (160280563/625000000) (673016081/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (34801151/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (248926943/2500000000) := imul_nn (34801151/400000000) (248926943/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2444926/9765625) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (720967479/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (699354251/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1795385613/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp113 rp114 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-276183383/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-85965813/5000000000) := imul_px (-276183383/10000000000) (-85965813/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (25818067/100000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2689089893/10000000000) := imul_nn (25818067/100000000) (2689089893/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2227420841/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3432905769/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3281160951/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2242237753/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp115 rp116 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2478668929/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-589334739/2500000000) := imul_px (-2478668929/10000000000) (-589334739/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (163093063/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (385996437/5000000000) := imul_nn (163093063/2500000000) (385996437/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-31406011/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1075566813/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3933533203/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (262823419/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp117 rp118 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-858855133/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1582213817/10000000000) := imul_px (-858855133/5000000000) (-1582213817/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1826778891/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1691176143/10000000000) := imul_px (-1826778891/10000000000) (-1691176143/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-984479177/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-126661751/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (263344289/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3565292237/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp119 rp120 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (558301001/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (673612661/10000000000) := imul_nn (558301001/10000000000) (673612661/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2289301729/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-543029317/2500000000) := imul_px (-2289301729/10000000000) (-543029317/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1410657353/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (166965657/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-182547417/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1393174969/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp121 rp122 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt39.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (101571461/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (269004179/1250000000) := imul_nn (101571461/500000000) (269004179/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-82524943/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-88264357/1250000000) := imul_px (-82524943/1000000000) (-88264357/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (620771867/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2318999089/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1007796847/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (687060113/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp123 rp124 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1780321331/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (476832597/2500000000) := imul_nn (1780321331/10000000000) (476832597/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1041594799/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (583863123/5000000000) := imul_nn (1041594799/10000000000) (583863123/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1200546599/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4226329477/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (528093/156250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1854786359/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp126 rp127 h1 h2
  have hx17r : (1999540317567011037/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80069442316398013971/2048000000000000000) := imul_nn (1999540317567011037/51200000000000000) (80069442316398013971/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1420197/1048576) (1465435/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1409/1024) (22619/1048576) (by norm_num) hx17
  have hc17r : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2147528007/10000000000) := cos_encl2 _ (1409/1024) (isub (1723815831/10000000000) (2147528007/10000000000) (imul_nn (967723359/5000000000) (12099357/62500000) pt125.1 hd17.1 (by norm_num)) (imul_px (-211630887/10000000000) (211630887/10000000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852585319/10000000000) := sin_encl2 _ (1409/1024) (iadd (610423979/625000000) (9852585319/10000000000) (imul_nn (980854321/1000000000) (9810825773/10000000000) pt125.2 hd17.1 (by norm_num)) (imul_px (-20879773/5000000000) (20879773/5000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2147528007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9852585319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (87559459/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (456076237/10000000000) := imul_nn (87559459/2500000000) (456076237/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (496093771/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2092419759/10000000000) := imul_nn (496093771/2500000000) (2092419759/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1375665517/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2341202857/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (504543259/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1973603059/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp129 rp130 h1 h2
  have hx18r : (1019939934067277169/25600000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4084239812496440633/102400000000000000) := imul_nn (1019939934067277169/25600000000000000) (4084239812496440633/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2246127/1048576) (2292241/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (277/128) (23057/1048576) (by norm_num) hx18
  have hc18r : (-5773034373/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2703527487/5000000000) := cos_encl2 _ (277/128) (isub (-5773034373/10000000000) (-2703527487/5000000000) (imul_py (-5590720467/10000000000) (-69867111/125000000) pt128.1 hd18.1 (by norm_num)) (imul_px (-91156953/5000000000) (91156953/5000000000) pt128.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1020781591/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4207062203/5000000000) := sin_encl2 _ (277/128) (iadd (1020781591/1250000000) (4207062203/5000000000) (imul_nn (8289186347/10000000000) (8291190787/10000000000) pt128.2 hd18.1 (by norm_num)) (imul_nx (-122933619/10000000000) (122933619/10000000000) pt128.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5773034373/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2703527487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1020781591/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (4207062203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-594151727/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-212764761/2000000000) := imul_px (-594151727/5000000000) (-212764761/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (803344343/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (865968609/5000000000) := imul_nn (803344343/5000000000) (865968609/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (78151379/500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3618581909/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1812430861/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (709892917/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp132 rp133 h1 h2
  have hx19r : (8312151238184203677/204800000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10401598748781010337/256000000000000000) := imul_nn (8312151238184203677/204800000000000000) (10401598748781010337/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3027443/1048576) (3074573/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5959/2048) (23565/1048576) (by norm_num) hx19
  have hc19r : (-9783913279/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9678145217/10000000000) := cos_encl2 _ (5959/2048) (isub (-9783913279/10000000000) (-9678145217/10000000000) (imul_py (-973225807/1000000000) (-4864900213/5000000000) pt131.1 hd19.1 (by norm_num)) (imul_px (-51655209/10000000000) (51655209/10000000000) pt131.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1039607139/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (251722731/1000000000) := sin_encl2 _ (5959/2048) (iadd (1039607139/5000000000) (251722731/1000000000) (imul_nn (2297930577/10000000000) (2298511011/10000000000) pt131.2 hd19.1 (by norm_num)) (imul_nx (-218716299/10000000000) (218716299/10000000000) pt131.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9783913279/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9678145217/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1039607139/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (251722731/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-488803747/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-369422109/2000000000) := imul_px (-488803747/2500000000) (-369422109/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (396825893/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (503042129/10000000000) := imul_nn (396825893/10000000000) (503042129/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-24511713/625000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (442867841/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (804337523/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1236437093/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-401348981/5000000000) (1110687/62500000) hM hS19 (by norm_num)
  have e2 := imul_nn (13858916183/2500000000) (42654966657/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-9287271193/2500000000) (-7019020071/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (8741940999/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (50392542879/10000000000) := iadd (8741940999/5000000000) (50392542879/10000000000) (iadd (5463296677/1000000000) (42743821617/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2705959067/5000000000) (24445093857/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2801302789/10000000000) (-1759488331/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (7539691967/10000000000) (9557800451/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-6605115127/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (19706704679/10000000000) := isub (-6605115127/5000000000) (19706704679/10000000000) (isub (-3652429803/10000000000) (13623198323/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (808110863/10000000000) (110744599/1250000000) hM hr19 (by norm_num)
  have u2 := imul_nn (5469919413/10000000000) (54231543/78125000) hT hi19 (by norm_num)
  have hY := iadd (1569507569/2500000000) (978449287/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13490315131/5000000000) (-12730451827/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-45588193/2000000000) (-2712677/156250000) hM hi19 (by norm_num)
  have hYI := isub (-13403509467/5000000000) (-25232962689/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-476690040231/2500000000) (-1902428674697/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12922668457/10000000000) (4312286377/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (175699803307/5000000000) (93203151129/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (102560989/2000000000) (54231543/625000000) hwi hi19 (by norm_num)
  have hZ := iadd (351912411559/10000000000) (93420077301/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3372578783/10000000000) (-2386959717/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-19183613817/2000000000) (-7549329577/1000000000) hw hi19 (by norm_num)
  have hZI := isub (72120716987/10000000000) (11691388671/1250000000) g3 g4 (by norm_num)
  have hPR2 : (15113560339/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (24446238233/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-34678747/1250000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (3352043831/1000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15113560339/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (35/64) (9/16) (28261/2048) (3352755/16777216) (15113560339/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt73.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt73.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt73.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt73.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-211811507/312500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6730723979/10000000000) := imul_px (-211811507/312500000) (-6730723979/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1028709387/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-951215767/10000000000) := imul_px (-1028709387/10000000000) (-951215767/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (100688493/312500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3269276021/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1028709387/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-951215767/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp136 rp137 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-59102109/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-580136637/1250000000) := imul_px (-59102109/125000000) (-580136637/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1377106193/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2856382387/10000000000) := imul_nn (1377106193/5000000000) (2856382387/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-94133559/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-54872683/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1725502999/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (95258331/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp138 rp139 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt75.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt75.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt75.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt75.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (88512661/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1125685557/2500000000) := imul_nn (88512661/200000000) (1125685557/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (256496057/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1392208589/10000000000) := imul_nn (256496057/2000000000) (1392208589/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1459748053/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3130925153/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (751995821/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3297375209/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp140 rp141 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4049657393/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3975649839/10000000000) := imul_px (-4049657393/10000000000) (-3975649839/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-995370537/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-17684039/200000000) := imul_px (-995370537/10000000000) (-17684039/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-1130161287/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-422362343/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2012612747/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2413173259/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp142 rp143 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt77.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt77.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt77.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt77.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (849514227/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (174282997/500000000) := imul_nn (849514227/2500000000) (174282997/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-59535741/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-343545043/2500000000) := imul_px (-59535741/400000000) (-343545043/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2267895621/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1320467627/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (262109611/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1038993087/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp144 rp145 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt78.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt78.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt78.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt78.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-61254233/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-503396481/10000000000) := imul_px (-61254233/1000000000) (-503396481/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (167205701/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (426556651/1250000000) := imul_nn (167205701/500000000) (426556651/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1655353291/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2137538773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1934166621/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (890289259/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp146 rp147 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt79.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt79.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt79.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt79.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1464359381/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2838575651/10000000000) := imul_px (-1464359381/5000000000) (-2838575651/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-350253493/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-643440937/5000000000) := imul_px (-350253493/2500000000) (-643440937/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1273365471/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-350518439/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (246731927/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3164564421/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp148 rp149 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1352022567/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (731949339/5000000000) := imul_nn (1352022567/10000000000) (731949339/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-41788743/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-645531639/2500000000) := imul_px (-41788743/156250000) (-645531639/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (9832137/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (3814309/50000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-103580141/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (116487573/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp150 rp151 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt81.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt81.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt81.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt81.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2575533473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2659224549/10000000000) := imul_nn (2575533473/10000000000) (2659224549/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (195362331/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1087378641/10000000000) := imul_nn (195362331/2000000000) (1087378641/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2654190569/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3422086349/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (769651373/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (834908253/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp152 rp153 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt82.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt82.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt82.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt82.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-186559027/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-270127013/10000000000) := imul_px (-186559027/5000000000) (-270127013/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (261908387/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2680917937/10000000000) := imul_nn (261908387/1000000000) (2680917937/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (456214503/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (393994917/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3388735243/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4350734443/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp154 rp155 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt83.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt83.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt83.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt83.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-625601313/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-19442533/80000000) := imul_px (-625601313/2500000000) (-19442533/80000000) hp12 hc12 (by norm_num)
  have hi12 : (143341403/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (135854973/2000000000) := imul_nn (143341403/2500000000) (135854973/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-221332737/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (721642711/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (792420171/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1257502327/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp156 rp157 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt84.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt84.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt84.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt84.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1647242209/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-771746633/5000000000) := imul_px (-1647242209/10000000000) (-771746633/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-377873709/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-895087371/5000000000) := imul_px (-377873709/2000000000) (-895087371/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-934287473/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-164370111/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (207273231/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1619917283/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp158 rp159 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt85.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt85.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt85.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt85.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (657956493/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (152558607/2000000000) := imul_nn (657956493/10000000000) (152558607/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2264561081/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1094741813/5000000000) := imul_px (-2264561081/10000000000) (-1094741813/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1210618453/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-738219/125000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-191828771/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (52517547/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp160 rp161 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt86.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt86.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt86.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt86.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (421252347/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (545104571/2500000000) := imul_nn (421252347/2000000000) (545104571/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-368792799/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-126856593/2000000000) := imul_px (-368792799/5000000000) (-126856593/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (447821641/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (530340191/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-929414369/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16642719/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp162 rp163 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt87.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt87.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt87.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt87.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (13826329/78125000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (464986917/2500000000) := imul_nn (13826329/78125000) (464986917/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1141843901/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (622358733/5000000000) := imul_nn (1141843901/10000000000) (622358733/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1332706697/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (248831777/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (53107383/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1660785441/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-112751899/625000000) (-593470951/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1465691163/5000000000) (11471421313/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (27652658/9765625) (464986917/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (14721836867/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (12878765853/2500000000) := iadd (14721836867/5000000000) (12878765853/2500000000) (iadd (563675971/5000000000) (5438975181/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36780882777/10000000000) (54999598711/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-752543403/10000000000) (-3783901/400000000) hM hI16 (by norm_num)
  have f3 := icmul (1141843901/625000000) (622358733/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8480000423/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (18741319849/5000000000) := isub (8480000423/5000000000) (18741319849/5000000000) (isub (18437740151/5000000000) (27876071057/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-210697197/2500000000) (-788100753/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3939166319/2500000000) (1074693193/625000000) hT hi16 (by norm_num)
  have hY := iadd (1864234561/1250000000) (3281398067/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24421617741/10000000000) (205553279/80000000) hT hr16 (by norm_num)
  have v2 := imul_py (-282006301/5000000000) (-254238681/5000000000) hM hi16 (by norm_num)
  have hYI := isub (24930095103/10000000000) (26258172477/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477726144791/2500000000) (-476661658883/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1293685913/1000000000) (7554779053/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-355418251579/10000000000) (-33743262297/1000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1477187369/10000000000) (14693071/78125000) hwi hi16 (by norm_num)
  have hZ := iadd (-35394106421/1000000000) (-167775954941/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2289526663/10000000000) (2810298737/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-47570726111/2000000000) (-108854641607/5000000000) hw hi16 (by norm_num)
  have hZI := isub (219998809877/10000000000) (60165982323/2500000000) g3 g4 (by norm_num)
  have hPR2 : (19396735523/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (42310458971/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4976741741/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (26271050113/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19396735523/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4976741741/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (35/64) (71/128) (7073/512) (1841565/8388608) (19396735523/10000000000) (4976741741/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c31
end EM

#print axioms EM.RB2_G4x_c31.tile0
#print axioms EM.RB2_G4x_c31.tile1
#print axioms EM.RB2_G4x_c31.tile2
#print axioms EM.RB2_G4x_c31.tile3
#print axioms EM.RB2_G4x_c31.tile4
#print axioms EM.RB2_G4x_c31.tile5
