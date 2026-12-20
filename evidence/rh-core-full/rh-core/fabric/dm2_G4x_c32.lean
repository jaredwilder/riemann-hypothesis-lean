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
namespace RB2_G4x_c32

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

theorem pt0 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9579529611/10000000000) ≤ Real.cos (149/512) ∧ Real.cos (149/512) ≤ (2394882403/2500000000)) ∧ ((1434626469/5000000000) ≤ Real.sin (149/512) ∧ Real.sin (149/512) ≤ (2869252939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2308428139/2500000000) ≤ Real.cos (12061/2048) ∧ Real.cos (12061/2048) ≤ (9233712557/10000000000)) ∧ ((-1919541119/5000000000) ≤ Real.sin (12061/2048) ∧ Real.sin (12061/2048) ≤ (-3839082237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-407125357/2500000000) ≤ Real.cos (111/64) ∧ Real.cos (111/64) ≤ (-1628501427/10000000000)) ∧ ((9866508151/10000000000) ≤ Real.sin (111/64) ∧ Real.sin (111/64) ≤ (1233313519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((4721362647/10000000000) ≤ Real.cos (5329/1024) ∧ Real.cos (5329/1024) ≤ (590170331/1250000000)) ∧ ((-8815255797/10000000000) ≤ Real.sin (5329/1024) ∧ Real.sin (5329/1024) ≤ (-2203813949/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9303286669/10000000000) ≤ Real.cos (769/2048) ∧ Real.cos (769/2048) ≤ (930328667/1000000000)) ∧ ((916817087/2500000000) ≤ Real.sin (769/2048) ∧ Real.sin (769/2048) ≤ (3667268349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9692759817/10000000000) ≤ Real.cos (5925/2048) ∧ Real.cos (5925/2048) ≤ (-1211594977/1250000000)) ∧ ((1229878769/5000000000) ≤ Real.sin (5925/2048) ∧ Real.sin (5925/2048) ≤ (2459757539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6551205031/10000000000) ≤ Real.cos (2047/512) ∧ Real.cos (2047/512) ≤ (-655120503/1000000000)) ∧ ((-151104881/200000000) ≤ Real.sin (2047/512) ∧ Real.sin (2047/512) ≤ (-7555244049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4762349949/5000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (9524699899/10000000000)) ∧ ((-761581079/2500000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-609264863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9882680867/10000000000) ≤ Real.cos (1687/512) ∧ Real.cos (1687/512) ≤ (-4941340433/5000000000)) ∧ ((-1527291361/10000000000) ≤ Real.sin (1687/512) ∧ Real.sin (1687/512) ≤ (-9545571/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-8643969471/10000000000) ≤ Real.cos (5355/2048) ∧ Real.cos (5355/2048) ≤ (-864396947/1000000000)) ∧ ((628512527/1250000000) ≤ Real.sin (5355/2048) ∧ Real.sin (5355/2048) ≤ (5028100217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((1906706001/2000000000) ≤ Real.cos (157/512) ∧ Real.cos (157/512) ≤ (4766765003/5000000000)) ∧ ((603715351/2000000000) ≤ Real.sin (157/512) ∧ Real.sin (157/512) ≤ (754644189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((58179461/62500000) ≤ Real.cos (6051/1024) ∧ Real.cos (6051/1024) ≤ (9308713761/10000000000)) ∧ ((-3653470697/10000000000) ≤ Real.sin (6051/1024) ∧ Real.sin (6051/1024) ≤ (-456683837/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1844884273/10000000000) ≤ Real.cos (3597/2048) ∧ Real.cos (3597/2048) ≤ (-115305267/625000000)) ∧ ((9828346861/10000000000) ≤ Real.sin (3597/2048) ∧ Real.sin (3597/2048) ≤ (4914173431/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-4480329419/5000000000) ≤ Real.cos (461/128) ∧ Real.cos (461/128) ≤ (-8960658837/10000000000)) ∧ ((-1109802719/2500000000) ≤ Real.sin (461/128) ∧ Real.sin (461/128) ≤ (-35513687/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4939396643/10000000000) ≤ Real.cos (10709/2048) ∧ Real.cos (10709/2048) ≤ (1234849161/2500000000)) ∧ ((-4347480903/5000000000) ≤ Real.sin (10709/2048) ∧ Real.sin (10709/2048) ≤ (-1738992361/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((9203368553/10000000000) ≤ Real.cos (823/2048) ∧ Real.cos (823/2048) ≤ (4601684277/5000000000)) ∧ ((977816677/2500000000) ≤ Real.sin (823/2048) ∧ Real.sin (823/2048) ≤ (3911266709/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-1474144723/10000000000) ≤ Real.cos (55/32) ∧ Real.cos (55/32) ≤ (-737072361/5000000000)) ∧ ((9890748067/10000000000) ≤ Real.sin (55/32) ∧ Real.sin (55/32) ≤ (2472687017/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-9757457157/10000000000) ≤ Real.cos (2991/1024) ∧ Real.cos (2991/1024) ≤ (-2439364289/2500000000)) ∧ ((2189070541/10000000000) ≤ Real.sin (2991/1024) ∧ Real.sin (2991/1024) ≤ (1094535271/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-3163540191/5000000000) ≤ Real.cos (1031/256) ∧ Real.cos (1031/256) ≤ (-6327080381/10000000000)) ∧ ((-7743904303/10000000000) ≤ Real.sin (1031/256) ∧ Real.sin (1031/256) ≤ (-3871952151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((132972607/400000000) ≤ Real.cos (10345/2048) ∧ Real.cos (10345/2048) ≤ (415539397/1250000000)) ∧ ((-4715636983/5000000000) ≤ Real.sin (10345/2048) ∧ Real.sin (10345/2048) ≤ (-1886254793/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((4806944557/5000000000) ≤ Real.cos (12297/2048) ∧ Real.cos (12297/2048) ≤ (1922777823/2000000000)) ∧ ((-550386631/2000000000) ≤ Real.sin (12297/2048) ∧ Real.sin (12297/2048) ≤ (-1375966577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((4088819437/5000000000) ≤ Real.cos (157/256) ∧ Real.cos (157/256) ≤ (65421111/80000000)) ∧ ((2877769207/5000000000) ≤ Real.sin (157/256) ∧ Real.sin (157/256) ≤ (1151107683/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-987433513/1000000000) ≤ Real.cos (6759/2048) ∧ Real.cos (6759/2048) ≤ (-9874335129/10000000000)) ∧ ((-1580349881/10000000000) ≤ Real.sin (6759/2048) ∧ Real.sin (6759/2048) ≤ (-39508747/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-2171352089/2500000000) ≤ Real.cos (1343/512) ∧ Real.cos (1343/512) ≤ (-1737081671/2000000000)) ∧ ((1239044029/2500000000) ≤ Real.sin (1343/512) ∧ Real.sin (1343/512) ≤ (4956176117/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((9502077159/10000000000) ≤ Real.cos (649/2048) ∧ Real.cos (649/2048) ≤ (237551929/250000000)) ∧ ((124646891/400000000) ≤ Real.sin (649/2048) ∧ Real.sin (649/2048) ≤ (779043069/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((-9661966133/10000000000) ≤ Real.cos (871/256) ∧ Real.cos (871/256) ≤ (-2415491533/2500000000)) ∧ ((-1289031657/5000000000) ≤ Real.sin (871/256) ∧ Real.sin (871/256) ≤ (-2578063313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((9357792019/10000000000) ≤ Real.cos (6065/1024) ∧ Real.cos (6065/1024) ≤ (467889601/500000000)) ∧ ((-3525865643/10000000000) ≤ Real.sin (6065/1024) ∧ Real.sin (6065/1024) ≤ (-1762932821/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-994325559/5000000000) ≤ Real.cos (3627/2048) ∧ Real.cos (3627/2048) ≤ (-1988651117/10000000000)) ∧ ((9800268707/10000000000) ≤ Real.sin (3627/2048) ∧ Real.sin (3627/2048) ≤ (2450067177/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-4445102591/5000000000) ≤ Real.cos (463/128) ∧ Real.cos (463/128) ≤ (-8890205181/10000000000)) ∧ ((-4578673589/10000000000) ≤ Real.sin (463/128) ∧ Real.sin (463/128) ≤ (-1144668397/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((2541529651/5000000000) ≤ Real.cos (10743/2048) ∧ Real.cos (10743/2048) ≤ (5083059303/10000000000)) ∧ ((-107647071/125000000) ≤ Real.sin (10743/2048) ∧ Real.sin (10743/2048) ≤ (-8611765679/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((4567592461/5000000000) ≤ Real.cos (429/1024) ∧ Real.cos (429/1024) ≤ (9135184923/10000000000)) ∧ ((4067972029/10000000000) ≤ Real.sin (429/1024) ∧ Real.sin (429/1024) ≤ (406797203/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-330516941/2000000000) ≤ Real.cos (3557/2048) ∧ Real.cos (3557/2048) ≤ (-6455409/39062500)) ∧ ((9862502917/10000000000) ≤ Real.sin (3557/2048) ∧ Real.sin (3557/2048) ≤ (4931251459/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-9797371897/10000000000) ≤ Real.cos (6021/2048) ∧ Real.cos (6021/2048) ≤ (-1224671487/1250000000)) ∧ ((400574783/2000000000) ≤ Real.sin (6021/2048) ∧ Real.sin (6021/2048) ≤ (500718479/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-772309399/1250000000) ≤ Real.cos (8287/2048) ∧ Real.cos (8287/2048) ≤ (-6178475191/10000000000)) ∧ ((-7862979353/10000000000) ≤ Real.sin (8287/2048) ∧ Real.sin (8287/2048) ≤ (-982872419/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((3512446107/10000000000) ≤ Real.cos (5193/1024) ∧ Real.cos (5193/1024) ≤ (878111527/2500000000)) ∧ ((-4681418651/5000000000) ≤ Real.sin (5193/1024) ∧ Real.sin (5193/1024) ≤ (-9362837301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((96682997/100000000) ≤ Real.cos (12339/2048) ∧ Real.cos (12339/2048) ≤ (9668299701/10000000000)) ∧ ((-2554208469/10000000000) ≤ Real.sin (12339/2048) ∧ Real.sin (12339/2048) ≤ (-638552117/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((1006875187/1250000000) ≤ Real.cos (1299/2048) ∧ Real.cos (1299/2048) ≤ (8055001497/10000000000)) ∧ ((2962977847/5000000000) ≤ Real.sin (1299/2048) ∧ Real.sin (1299/2048) ≤ (1185191139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((984685337/10000000000) ≤ Real.cos (3015/2048) ∧ Real.cos (3015/2048) ≤ (492342669/5000000000)) ∧ ((9951401649/10000000000) ≤ Real.sin (3015/2048) ∧ Real.sin (3015/2048) ≤ (199028033/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-4933250449/5000000000) ≤ Real.cos (6769/2048) ∧ Real.cos (6769/2048) ≤ (-9866500897/10000000000)) ∧ ((-814272689/5000000000) ≤ Real.sin (6769/2048) ∧ Real.sin (6769/2048) ≤ (-1628545377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((9468055057/10000000000) ≤ Real.cos (671/2048) ∧ Real.cos (671/2048) ≤ (4734027529/5000000000)) ∧ ((1609031807/5000000000) ≤ Real.sin (671/2048) ∧ Real.sin (671/2048) ≤ (643612723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((1881024229/2000000000) ≤ Real.cos (6079/1024) ∧ Real.cos (6079/1024) ≤ (4702560573/5000000000)) ∧ ((-3397601543/10000000000) ≤ Real.sin (6079/1024) ∧ Real.sin (6079/1024) ≤ (-1698800771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-532997813/2500000000) ≤ Real.cos (3657/2048) ∧ Real.cos (3657/2048) ≤ (-2131991251/10000000000)) ∧ ((9770087681/10000000000) ≤ Real.sin (3657/2048) ∧ Real.sin (3657/2048) ≤ (4885043841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-881758111/1000000000) ≤ Real.cos (465/128) ∧ Real.cos (465/128) ≤ (-8817581109/10000000000)) ∧ ((-1179254621/2500000000) ≤ Real.sin (465/128) ∧ Real.sin (465/128) ≤ (-4717018483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((5225321041/10000000000) ≤ Real.cos (10777/2048) ∧ Real.cos (10777/2048) ≤ (2612660521/5000000000)) ∧ ((-1705239221/2000000000) ≤ Real.sin (10777/2048) ∧ Real.sin (10777/2048) ≤ (-1065774513/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((9062269977/10000000000) ≤ Real.cos (447/1024) ∧ Real.cos (447/1024) ≤ (4531134989/5000000000)) ∧ ((1056978679/2500000000) ≤ Real.sin (447/1024) ∧ Real.sin (447/1024) ≤ (4227914717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-915242653/5000000000) ≤ Real.cos (1797/1024) ∧ Real.cos (1797/1024) ≤ (-366097061/2000000000)) ∧ ((4915519391/5000000000) ≤ Real.sin (1797/1024) ∧ Real.sin (1797/1024) ≤ (9831038783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-9832846011/10000000000) ≤ Real.cos (6059/2048) ∧ Real.cos (6059/2048) ≤ (-983284601/1000000000)) ∧ ((182075241/1000000000) ≤ Real.sin (6059/2048) ∧ Real.sin (6059/2048) ≤ (1820752411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-6023732727/10000000000) ≤ Real.cos (8327/2048) ∧ Real.cos (8327/2048) ≤ (-3011866363/5000000000)) ∧ ((-498884083/625000000) ≤ Real.sin (8327/2048) ∧ Real.sin (8327/2048) ≤ (-7982145327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((1849584681/5000000000) ≤ Real.cos (10427/2048) ∧ Real.cos (10427/2048) ≤ (3699169363/10000000000)) ∧ ((-9290648311/10000000000) ≤ Real.sin (10427/2048) ∧ Real.sin (10427/2048) ≤ (-929064831/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((2429661057/2500000000) ≤ Real.cos (12381/2048) ∧ Real.cos (12381/2048) ≤ (9718644229/10000000000)) ∧ ((-588852399/2500000000) ≤ Real.sin (12381/2048) ∧ Real.sin (12381/2048) ≤ (-471081919/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((3964406657/5000000000) ≤ Real.cos (671/1024) ∧ Real.cos (671/1024) ≤ (1585762663/2000000000)) ∧ ((1218752139/2000000000) ≤ Real.sin (671/1024) ∧ Real.sin (671/1024) ≤ (761720087/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((770674893/10000000000) ≤ Real.cos (3059/2048) ∧ Real.cos (3059/2048) ≤ (385337447/5000000000)) ∧ ((9970258783/10000000000) ≤ Real.sin (3059/2048) ∧ Real.sin (3059/2048) ≤ (311570587/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-421335219/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6694373833/10000000000) := imul_px (-421335219/625000000) (-6694373833/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-255788449/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-946078603/10000000000) := imul_px (-255788449/2500000000) (-946078603/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (203664781/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3305626167/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-255788449/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-946078603/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2343880479/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-9202859/20000000) := imul_px (-2343880479/5000000000) (-9202859/20000000) hp3 hc3 (by norm_num)
  have hi3 : (2730674403/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (70799281/250000000) := imul_nn (2730674403/10000000000) (70799281/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-714562231/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1295803333/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1707520607/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1885892637/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4377959953/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1113559797/2500000000) := imul_nn (4377959953/10000000000) (1113559797/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (253733071/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (43037871/312500000) := imul_nn (253733071/2000000000) (43037871/312500000) hp4 hs4 (by norm_num)
  have hS4 : (2948835491/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (631687171/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1488092981/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3263104509/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1999528603/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4907467/12500000) := imul_px (-1999528603/5000000000) (-4907467/12500000) hp5 hc5 (by norm_num)
  have hi5 : (-245733363/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-109144217/1250000000) := imul_px (-245733363/2500000000) (-109144217/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-210044343/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-153507549/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (199325251/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2389950773/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt12.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1675410993/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1718603619/5000000000) := imul_nn (1675410993/5000000000) (1718603619/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1467703989/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1355078287/10000000000) := imul_px (-1467703989/10000000000) (-1355078287/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2300600271/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2669669493/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (525548521/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (517436243/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-603300619/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-495801531/10000000000) := imul_px (-603300619/10000000000) (-495801531/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1646829997/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3360967937/10000000000) := imul_nn (1646829997/5000000000) (3360967937/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (424324913/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1086933981/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (763841703/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4395840423/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2881524511/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2792833831/10000000000) := imul_px (-2881524511/10000000000) (-2792833831/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-689218807/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-6330723/50000000) := imul_px (-689218807/5000000000) (-6330723/50000000) hp8 hs8 (by norm_num)
  have hS8 : (-1184224859/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-618965869/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2440770901/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3129695823/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (265802387/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (359746027/2500000000) := imul_nn (265802387/2000000000) (359746027/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2628961711/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-101527211/400000000) := imul_px (-2628961711/10000000000) (-101527211/400000000) hp9 hs9 (by norm_num)
  have hS9 : (36196769/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (820018239/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-18819081/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (147878887/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (316202039/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1305907899/5000000000) := imul_nn (316202039/1250000000) (1305907899/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (59962303/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (66749551/625000000) := imul_nn (59962303/625000000) (66749551/625000000) hp10 hs10 (by norm_num)
  have hS10 : (668600847/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3431834037/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (385603019/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (414877091/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-366193291/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-10604549/400000000) := imul_px (-366193291/10000000000) (-10604549/400000000) hp11 hc11 (by norm_num)
  have hi11 : (2570476291/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2631162313/10000000000) := imul_nn (2570476291/10000000000) (2631162313/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2308210097/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (395840039/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3341682329/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4290670677/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2454293763/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-148974463/625000000) := imul_px (-2454293763/10000000000) (-148974463/625000000) hp12 hc12 (by norm_num)
  have hi12 : (35146381/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (33310753/500000000) := imul_nn (35146381/625000000) (33310753/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-73041833/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (97891113/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (156160977/400000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4956885737/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-322912459/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-23638619/156250000) := imul_px (-322912459/2000000000) (-23638619/156250000) hp13 hc13 (by norm_num)
  have hi13 : (-925942523/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-438664783/2500000000) := imul_px (-925942523/5000000000) (-438664783/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1760645961/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-91217839/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2052139379/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (640445321/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (80566231/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (747227233/10000000000) := imul_nn (80566231/1250000000) (747227233/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2218349713/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2144803741/10000000000) := imul_px (-2218349713/10000000000) (-2144803741/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1116116113/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (17484521/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-83105167/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (66088929/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2062168327/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2134772577/10000000000) := imul_nn (2062168327/10000000000) (2134772577/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-722144701/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-621004607/10000000000) := imul_px (-722144701/10000000000) (-621004607/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (473026107/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1076128549/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-177671007/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (436418257/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-958426989/10000000000) (-413897843/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1227213899/1000000000) (1205775911/2000000000) hT hI15 (by norm_num)
  have e3 := icmul (6186504981/2000000000) (6404317731/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (8850979463/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (37636570367/10000000000) := iadd (8850979463/5000000000) (37636570367/10000000000) (iadd (-13230565979/10000000000) (350936357/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13054873837/10000000000) (14866127397/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-97171253/5000000000) (197797801/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-2166434103/2000000000) (-1863013821/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1098717367/500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (8151753563/2000000000) := isub (1098717367/500000000) (8151753563/2000000000) (isub (2531855647/2000000000) (299265973/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-475320457/5000000000) (-902198643/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4988017061/5000000000) (-8569439061/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-2731668759/2500000000) (-1183954713/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (28456513227/10000000000) (14745357849/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (54337903/2000000000) (321580063/10000000000) hM hi15 (by norm_num)
  have hYI := isub (7033733291/2500000000) (29219026183/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955448017121/5000000000) (-190663809061/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15093002319/10000000000) (17268066407/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-20396642257/500000000) (-7863617363/200000000) hw hr15 (by norm_num)
  have g2 := imul_px (-623502133/5000000000) (-937282397/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-204589924703/5000000000) (-394118150547/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1556215567/5000000000) (3686339463/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (23680620763/2000000000) (137994344529/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-26976382679/2000000000) (-1792449443/156250000) g3 g4 (by norm_num)
  have hPR2 : (2520569549/1250000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (8182072521/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1653872571/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6513496469/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2520569549/1250000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1653872571/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (71/128) (9/16) (7073/512) (933893/4194304) (2520569549/1250000000) (1653872571/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (56615/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (56615/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3924252762745161691/409600000000000000) := imul_nn (2451315004046953011/256000000000000000) (3924252762745161691/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (863047/262144) (864441/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1687/512) (697/262144) (by norm_num) hx2
  have hc2r : (-9886741697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878585103/10000000000) := cos_encl2 _ (1687/512) (isub (-9886741697/10000000000) (-9878585103/10000000000) (imul_py (-9882680867/10000000000) (-9882645933/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-406083/1000000000) (406083/1000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-388391967/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750504727/5000000000) := sin_encl2 _ (1687/512) (iadd (-388391967/2500000000) (-750504727/5000000000) (imul_py (-1527291361/10000000000) (-1527285961/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-26276507/10000000000) (26276507/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9886741697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9878585103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-388391967/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-750504727/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6990983747/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3473744389/5000000000) := imul_px (-6990983747/10000000000) (-3473744389/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-549269317/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-32988803/312500000) := imul_px (-549269317/5000000000) (-32988803/312500000) hp2 hs2 (by norm_num)
  have hS2 : (3009016253/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1526255611/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-549269317/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-32988803/312500000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12439586944599075677/819200000000000000) := imul_nn (3885242358871474997/256000000000000000) (12439586944599075677/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684289/262144) (686591/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5355/2048) (1151/262144) (by norm_num) hx3
  have hc3r : (-4333023217/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310904593/5000000000) := cos_encl2 _ (5355/2048) (isub (-4333023217/5000000000) (-4310904593/5000000000) (imul_py (-8643969471/10000000000) (-8643886149/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-22076963/10000000000) (22076963/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4990098529/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066053437/10000000000) := sin_encl2 _ (5355/2048) (iadd (4990098529/10000000000) (5066053437/10000000000) (imul_nn (5028051749/10000000000) (5028100217/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-1897661/500000000) (1897661/500000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4333023217/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4310904593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4990098529/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5066053437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2501672851/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4935261591/10000000000) := imul_px (-2501672851/5000000000) (-4935261591/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2856412277/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2924888169/10000000000) := imul_nn (2856412277/10000000000) (2924888169/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1994329449/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1882750369/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1757873643/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1869246473/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (784850552548529597/40960000000000000) := imul_nn (4902630008097194967/256000000000000000) (784850552548529597/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (163547/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (157/512) (2779/524288) (by norm_num) hx4
  have hc4r : (9517396047/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9549530039/10000000000) := cos_encl2 _ (157/512) (isub (9517396047/10000000000) (9549530039/10000000000) (imul_nn (119167451/125000000) (4766765003/5000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-16000033/10000000000) (16000033/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (593600333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3069109441/10000000000) := sin_encl2 _ (157/512) (iadd (593600333/2000000000) (3069109441/10000000000) (imul_nn (60370687/200000000) (754644189/2500000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-10106537/2000000000) (10106537/2000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9517396047/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9549530039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (593600333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3069109441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2353718121/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2387383079/5000000000) := imul_nn (2353718121/5000000000) (2387383079/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (367003709/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1534555087/10000000000) := imul_nn (367003709/2500000000) (1534555087/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2713106793/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2892015789/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3225888479/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (85095039/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1822366548250139177/81920000000000000) := imul_nn (11383554354639790191/512000000000000000) (1822366548250139177/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548325/1048576) (3561307/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6943/2048) (6491/1048576) (by norm_num) hx5
  have hc5r : (-1941588739/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209662821/1250000000) := cos_encl2 _ (6943/2048) (isub (-1941588739/2000000000) (-1209662821/1250000000) (imul_py (-2423178997/2500000000) (-387701211/400000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-15227707/10000000000) (15227707/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1259965531/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149992643/625000000) := sin_encl2 _ (6943/2048) (iadd (-1259965531/5000000000) (-149992643/625000000) (imul_py (-1229965121/5000000000) (-614970777/2500000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-3000041/500000000) (3000041/500000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941588739/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1209662821/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1259965531/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-149992643/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4341526089/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-534217991/1250000000) := imul_px (-4341526089/10000000000) (-534217991/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-281736967/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-10598493/100000000) := imul_px (-281736967/2500000000) (-10598493/100000000) hp5 hs5 (by norm_num)
  have hS5 : (-50888103/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1381728139/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2098940611/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (117197613/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4057618494015868847/163840000000000000) := imul_nn (12673114725843426833/512000000000000000) (4057618494015868847/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6188877/1048576) (6203571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6051/1024) (7347/1048576) (by norm_num) hx6
  have hc6r : (928288669/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667156167/5000000000) := cos_encl2 _ (6051/1024) (isub (928288669/1000000000) (4667156167/5000000000) (imul_nn (9308485263/10000000000) (9308713761/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_nx (-25598573/10000000000) (25598573/10000000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-232418347/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44851977/125000000) := sin_encl2 _ (6051/1024) (iadd (-232418347/625000000) (-44851977/125000000) (imul_py (-3653470697/10000000000) (-730676203/2000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-13044571/2000000000) (13044571/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (928288669/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4667156167/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-232418347/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44851977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1868520829/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (762143661/2000000000) := imul_nn (1868520829/5000000000) (762143661/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-11860553/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-361124103/2500000000) := imul_px (-11860553/78125000) (-361124103/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1054311181/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1214495083/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (580789827/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (112431981/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5508385154440849473/204800000000000000) := imul_nn (13763422484261622667/512000000000000000) (5508385154440849473/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1849431/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3597/2048) (7767/1048576) (by norm_num) hx7
  have hc7r : (-1917684691/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-886016621/5000000000) := cos_encl2 _ (3597/2048) (isub (-1917684691/10000000000) (-886016621/5000000000) (imul_py (-1844884273/10000000000) (-92241683/500000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-36400209/5000000000) (36400209/5000000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9814411831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460503067/2500000000) := sin_encl2 _ (3597/2048) (iadd (9814411831/10000000000) (2460503067/2500000000) (imul_nn (9828077237/10000000000) (4914173431/5000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-6832703/5000000000) (6832703/5000000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1917684691/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-886016621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9814411831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2460503067/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-362408479/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-659660323/10000000000) := imul_px (-362408479/5000000000) (-659660323/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (228345677/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1859966193/5000000000) := imul_nn (228345677/625000000) (1859966193/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (345951351/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1769329843/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4234320659/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2309694117/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23545516576450871821/819200000000000000) := imul_nn (14707890024294866773/512000000000000000) (23545516576450871821/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1892429/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (461/128) (4173/524288) (by norm_num) hx8
  have hc8r : (-4497996071/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8925041697/10000000000) := cos_encl2 _ (461/128) (isub (-4497996071/5000000000) (-8925041697/10000000000) (imul_py (-4480329419/5000000000) (-8960375001/10000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-4416663/1250000000) (4416663/1250000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2255266019/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367749097/10000000000) := sin_encl2 _ (461/128) (iadd (-2255266019/5000000000) (-4367749097/10000000000) (imul_py (-1109802719/2500000000) (-4439070259/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-35660581/5000000000) (35660581/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4497996071/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8925041697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2255266019/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367749097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-318056481/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-19403929/62500000) := imul_px (-318056481/1000000000) (-19403929/62500000) hp8 hc8 (by norm_num)
  have hi8 : (-1594714541/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-379836851/2500000000) := imul_px (-1594714541/10000000000) (-379836851/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-898379703/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1335298797/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1319803059/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (310004083/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24879173889188107853/819200000000000000) := imul_nn (3885242358873115933/128000000000000000) (24879173889188107853/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474257/1048576) (5491759/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10709/2048) (8751/1048576) (by norm_num) hx9
  have hc9r : (2433329961/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (626495169/1250000000) := cos_encl2 _ (10709/2048) (isub (2433329961/5000000000) (626495169/1250000000) (imul_nn (493922463/1000000000) (1234849161/2500000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-18141177/2500000000) (18141177/2500000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1747236811/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8653436757/10000000000) := sin_encl2 _ (10709/2048) (iadd (-1747236811/2000000000) (-8653436757/10000000000) (imul_py (-4347480903/5000000000) (-4347329503/5000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-41222249/10000000000) (41222249/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433329961/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (626495169/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1747236811/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8653436757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1594610197/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1670654581/10000000000) := imul_nn (1594610197/10000000000) (1670654581/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2912062741/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-708846453/2500000000) := imul_px (-2912062741/10000000000) (-708846453/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-202149209/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (41919473/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-272456623/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (132327509/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13036085503990841487/409600000000000000) := imul_nn (1628618436274026703/51200000000000000) (13036085503990841487/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (430637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (823/2048) (9261/1048576) (by norm_num) hx10
  have hc10r : (4584232691/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (369516511/400000000) := cos_encl2 _ (823/2048) (isub (4584232691/5000000000) (369516511/400000000) (imul_nn (9203009603/10000000000) (4601684277/5000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-34544221/10000000000) (34544221/10000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3829830213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3992550657/10000000000) := sin_encl2 _ (823/2048) (iadd (3829830213/10000000000) (3992550657/10000000000) (imul_nn (3911114161/10000000000) (3911266709/10000000000) pt66.2 hd10.1 (by norm_num)) (imul_px (-20320987/2500000000) (20320987/2500000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4584232691/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (369516511/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3829830213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3992550657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2847632287/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2921285877/10000000000) := imul_nn (2847632287/10000000000) (2921285877/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1189506391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (631277981/5000000000) := imul_nn (1189506391/10000000000) (631277981/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1322741539/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3256641661/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (114631221/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (76360549/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27151368173906054949/819200000000000000) := imul_nn (8480156632248125341/256000000000000000) (27151368173906054949/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (448177/262144) (452943/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (55/32) (2383/262144) (by norm_num) hx11
  have hc11r : (-1564055813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384172723/10000000000) := cos_encl2 _ (55/32) (isub (-1564055813/10000000000) (-1384172723/10000000000) (imul_py (-1474144723/10000000000) (-1474083813/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-8991109/1000000000) (8991109/1000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4938469401/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2476037167/2500000000) := sin_encl2 _ (55/32) (iadd (4938469401/5000000000) (2476037167/2500000000) (imul_nn (4945169701/5000000000) (2472687017/2500000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-67003/50000000) (67003/50000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1564055813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384172723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4938469401/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2476037167/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-235790381/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51199747/1250000000) := imul_px (-235790381/5000000000) (-51199747/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (91335561/312500000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (298621439/1000000000) := imul_nn (91335561/312500000) (298621439/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (543475579/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (569408737/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (95994693/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (451342537/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28136597995559635439/819200000000000000) := imul_nn (17575744733943896599/512000000000000000) (28136597995559635439/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526351/524288) (1536433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2991/1024) (5041/524288) (by norm_num) hx12
  have hc12r : (-9778504949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9735958339/10000000000) := cos_encl2 _ (2991/1024) (isub (-9778504949/10000000000) (-9735958339/10000000000) (imul_py (-9757457157/10000000000) (-9757006131/10000000000) pt72.1 hd12.1 (by norm_num)) (imul_px (-1315487/625000000) (1315487/625000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (419030389/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2282887951/10000000000) := sin_encl2 _ (2991/1024) (iadd (419030389/2000000000) (2282887951/10000000000) (imul_nn (1094484677/5000000000) (1094535271/5000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-93817409/10000000000) (93817409/10000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9778504949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9735958339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (419030389/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2282887951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2822812931/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2756491881/10000000000) := imul_px (-2822812931/10000000000) (-2756491881/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (593189609/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (659013383/10000000000) := imul_nn (593189609/10000000000) (659013383/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-129782123/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (22637951/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4432977329/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5172438753/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2904292157454709489/81920000000000000) := imul_nn (18141886805318816727/512000000000000000) (2904292157454709489/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4212593/1048576) (4233359/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1031/256) (10383/1048576) (by norm_num) hx13
  have hc13r : (-3201880263/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6250090053/10000000000) := cos_encl2 _ (1031/256) (isub (-3201880263/5000000000) (-6250090053/10000000000) (imul_py (-3163540191/5000000000) (-6326770197/10000000000) pt75.1 hd13.1 (by norm_num)) (imul_nx (-4792509/625000000) (4792509/625000000) pt75.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-487909691/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536174781/2000000000) := sin_encl2 _ (1031/256) (iadd (-487909691/625000000) (-1536174781/2000000000) (imul_py (-7743904303/10000000000) (-3871762329/5000000000) pt75.2 hd13.1 (by norm_num)) (imul_nx (-62650753/10000000000) (62650753/10000000000) pt75.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3201880263/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6250090053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-487909691/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1536174781/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-444021141/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1699071643/10000000000) := imul_px (-444021141/2500000000) (-1699071643/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2165149973/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1044013361/5000000000) := imul_px (-2165149973/10000000000) (-1044013361/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2424995179/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1608519839/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (566956839/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3084412031/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3735255767905461137/102400000000000000) := imul_nn (233325656154526067/6400000000000000) (3735255767905461137/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5286085/1048576) (5307195/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10345/2048) (10555/1048576) (by norm_num) hx14
  have hc14r : (1614605623/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1709625343/5000000000) := cos_encl2 _ (10345/2048) (isub (1614605623/5000000000) (1709625343/5000000000) (imul_nn (831036689/2500000000) (415539397/1250000000) pt78.1 hd14.1 (by norm_num)) (imul_nx (-9493551/1000000000) (9493551/1000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9464736631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587333343/625000000) := sin_encl2 _ (10345/2048) (iadd (-9464736631/10000000000) (-587333343/625000000) (imul_py (-4715636983/5000000000) (-9430796153/10000000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-6692533/2000000000) (6692533/2000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1614605623/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1709625343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9464736631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-587333343/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (169086153/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (456916839/5000000000) := imul_nn (169086153/2000000000) (456916839/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-252955863/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1230144799/5000000000) := imul_px (-252955863/1000000000) (-1230144799/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-789782207/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-694686161/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-130865637/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (624122433/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp82 rp83 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (119778329793322057/3200000000000000) := imul_nn (19154039072389289783/512000000000000000) (119778329793322057/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (785643/131072) (788373/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (12297/2048) (1365/131072) (by norm_num) hx15
  have hc15r : (9584708809/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9642548087/10000000000) := cos_encl2 _ (12297/2048) (isub (9584708809/10000000000) (9642548087/10000000000) (imul_nn (9613367781/10000000000) (1922777823/2000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-7164743/2500000000) (7164743/2500000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-356506673/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530332739/2000000000) := sin_encl2 _ (12297/2048) (iadd (-356506673/1250000000) (-530332739/2000000000) (imul_py (-550386631/2000000000) (-687945981/2500000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-100120229/10000000000) (100120229/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9584708809/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9642548087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-356506673/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-530332739/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1211475999/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1244848311/5000000000) := imul_nn (1211475999/5000000000) (1244848311/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-147279487/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-335161661/5000000000) := imul_px (-147279487/2000000000) (-335161661/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (13177931/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1795010461/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-998128709/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-46200889/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7848505525482793587/204800000000000000) := imul_nn (9805260016197664733/256000000000000000) (7848505525482793587/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (157989/262144) (163547/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (157/256) (2779/262144) (by norm_num) hx16
  have hc16r : (1014520581/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (823865359/1000000000) := cos_encl2 _ (157/256) (isub (1014520581/1250000000) (823865359/1000000000) (imul_nn (8177179363/10000000000) (65421111/80000000) pt84.1 hd16.1 (by norm_num)) (imul_px (-12202943/2000000000) (12202943/2000000000) pt84.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (708565437/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5842229923/10000000000) := sin_encl2 _ (157/256) (iadd (708565437/1250000000) (5842229923/10000000000) (imul_nn (1438803751/2500000000) (1151107683/2000000000) pt84.2 hd16.1 (by norm_num)) (imul_px (-21672877/2500000000) (21672877/2500000000) pt84.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1014520581/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (823865359/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (708565437/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5842229923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (24819521/125000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (102983219/500000000) := imul_nn (24819521/125000000) (102983219/500000000) hp16 hc16 (by norm_num)
  have hi16 : (346690941/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (730279089/5000000000) := imul_nn (346690941/2500000000) (730279089/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (176809329/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3854674841/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (77727011/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1414357289/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1927337421/10000000000) (-278474693/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (21475123/40000000) (4887319209/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (24819521/7812500) (102983219/31250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (35210430209/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (51111533451/10000000000) := iadd (35210430209/10000000000) (51111533451/10000000000) (iadd (3441443329/10000000000) (18156903371/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39080387/10000000) (13319849617/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-141435729/2000000000) (-47820329/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (346690941/156250000) (730279089/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3975684367/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (31798356889/10000000000) := isub (3975684367/2500000000) (31798356889/10000000000) (isub (9817917079/2500000000) (53986577113/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-102983219/1000000000) (-977268639/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (19157383013/10000000000) (5046966629/2500000000) hT hi16 (by norm_num)
  have hY := iadd (18127550823/10000000000) (19210597877/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5485889751/2000000000) (28468725311/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-730279089/10000000000) (-68254779/1000000000) hM hi16 (by norm_num)
  have hYI := isub (5622399309/2000000000) (72997511/25000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-956510920823/5000000000) (-59714127779/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2159690857/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-394018294541/10000000000) (-47426433549/1250000000) hw hr16 (by norm_num)
  have g2 := imul_nn (0) (63087083/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-394018294541/10000000000) (-379096032977/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (444823833/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-279407969551/10000000000) (-33123755441/1250000000) hw hi16 (by norm_num)
  have hZI := isub (33123755441/1250000000) (34981599173/1250000000) g3 g4 (by norm_num)
  have hPR2 : (5888238163/2500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (8014659907/2000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10481999/39062500) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (76799701/40000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5888238163/2500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10481999/39062500)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (65/128) (56615/4096) (2097153/8388608) (5888238163/2500000000) (10481999/39062500) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56615/4096) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56615/4096) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (3924252762734857761/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (3924252762734857761/409600000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3457689/1048576) (3463527/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6759/2048) (2919/1048576) (by norm_num) hx2
  have hc2r : (-987873447/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1233737191/1250000000) := cos_encl2 _ (6759/2048) (isub (-987873447/1000000000) (-1233737191/1250000000) (imul_py (-987433513/1000000000) (-2468574217/2500000000) pt87.1 hd2.1 (by norm_num)) (imul_nx (-219967/500000000) (219967/500000000) pt87.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-401959453/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62114233/400000000) := sin_encl2 _ (6759/2048) (iadd (-401959453/2500000000) (-62114233/400000000) (imul_py (-1580349881/10000000000) (-395085939/2500000000) pt87.2 hd2.1 (by norm_num)) (imul_nx (-27487931/10000000000) (27487931/10000000000) pt87.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-987873447/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1233737191/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-401959453/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-62114233/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6985321781/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-216918091/312500000) := imul_px (-6985321781/10000000000) (-216918091/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-142114161/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-546052309/5000000000) := imul_px (-142114161/1250000000) (-546052309/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3014678219/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (95581909/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-142114161/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-546052309/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (6219793472289228247/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (6219793472289228247/409600000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2745875/1048576) (2755053/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1343/512) (4589/1048576) (by norm_num) hx3
  have hc3r : (-4353549311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663634913/10000000000) := cos_encl2 _ (1343/512) (isub (-4353549311/5000000000) (-8663634913/10000000000) (imul_py (-2171352089/2500000000) (-8685325179/10000000000) pt88.1 hd3.1 (by norm_num)) (imul_px (-10845133/5000000000) (10845133/5000000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1229529433/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497093519/5000000000) := sin_encl2 _ (1343/512) (iadd (1229529433/2500000000) (2497093519/5000000000) (imul_nn (4956128653/10000000000) (4956176117/10000000000) pt88.2 hd3.1 (by norm_num)) (imul_nx (-38010921/10000000000) (38010921/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4353549311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8663634913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1229529433/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2497093519/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-6283809/12500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4959203307/10000000000) := imul_px (-6283809/12500000) (-4959203307/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (703802329/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2883396073/10000000000) := imul_nn (703802329/2500000000) (2883396073/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2012368981/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1900582219/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (419574007/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (358258291/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (7848505525474980717/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (7848505525474980717/409600000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (81647/262144) (84497/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (649/2048) (1425/262144) (by norm_num) hx4
  have hc4r : (9484997431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9519016497/10000000000) := cos_encl2 _ (649/2048) (isub (9484997431/10000000000) (9519016497/10000000000) (imul_nn (74233881/78125000) (237551929/250000000) pt89.1 hd4.1 (by norm_num)) (imul_px (-16939337/10000000000) (16939337/10000000000) pt89.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1532236739/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (395978129/1250000000) := sin_encl2 _ (649/2048) (iadd (1532236739/5000000000) (395978129/1250000000) (imul_nn (1558063117/5000000000) (779043069/2500000000) pt89.2 hd4.1 (by norm_num)) (imul_px (-12913189/2500000000) (12913189/2500000000) pt89.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9484997431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9519016497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1532236739/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395978129/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1172852859/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (594938673/1250000000) := imul_nn (1172852859/2500000000) (594938673/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (303146227/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (791956447/5000000000) := imul_nn (303146227/2000000000) (791956447/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (535808491/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (571785433/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3194027163/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3375204349/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (18223665482480749941/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (18223665482480749941/819200000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3561097/1048576) (3574135/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (871/256) (6519/1048576) (by norm_num) hx5
  have hc5r : (-9677993961/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9645751581/10000000000) := cos_encl2 _ (871/256) (isub (-9677993961/10000000000) (-9645751581/10000000000) (imul_py (-9661966133/10000000000) (-9661779409/10000000000) pt90.1 hd5.1 (by norm_num)) (imul_nx (-4006957/2500000000) (4006957/2500000000) pt90.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1319065893/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1258972509/5000000000) := sin_encl2 _ (871/256) (iadd (-1319065893/5000000000) (-1258972509/5000000000) (imul_py (-1289031657/5000000000) (-257801349/1000000000) pt90.2 hd5.1 (by norm_num)) (imul_nx (-7508559/1250000000) (7508559/1250000000) pt90.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9677993961/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9645751581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1319065893/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1258972509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1082033039/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4259810207/10000000000) := imul_px (-1082033039/2500000000) (-4259810207/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-58990443/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-69499301/625000000) := imul_px (-58990443/500000000) (-69499301/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1649089701/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-700441521/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2014218303/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2263215533/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (20288092470058691083/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (20288092470058691083/819200000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3101665/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6065/1024) (3615/524288) (by norm_num) hx6
  have hc6r : (9333258501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691051547/5000000000) := cos_encl2 _ (6065/1024) (isub (9333258501/10000000000) (4691051547/5000000000) (imul_nn (374302783/400000000) (467889601/500000000) pt91.1 hd6.1 (by norm_num)) (imul_nx (-12155537/5000000000) (12155537/5000000000) pt91.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3590388231/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86531481/250000000) := sin_encl2 _ (6065/1024) (iadd (-3590388231/10000000000) (-86531481/250000000) (imul_py (-3525865643/10000000000) (-881445457/2500000000) pt91.2 hd6.1 (by norm_num)) (imul_px (-16130647/2500000000) (16130647/2500000000) pt91.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9333258501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691051547/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3590388231/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-86531481/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3757320001/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3830228807/10000000000) := imul_nn (3757320001/10000000000) (3830228807/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1465770339/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-5443009/39062500) := imul_px (-1465770339/10000000000) (-5443009/39062500) hp6 hs6 (by norm_num)
  have hS6 : (21082303/100000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (485869153/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (137111991/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (869805229/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (22033540617742733417/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (22033540617742733417/819200000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1849257/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3627/2048) (7767/1048576) (by norm_num) hx7
  have hc7r : (-412248711/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479001031/2500000000) := cos_encl2 _ (3627/2048) (isub (-412248711/2000000000) (-479001031/2500000000) (imul_py (-994325559/5000000000) (-1988596561/10000000000) pt92.1 hd7.1 (by norm_num)) (imul_px (-72592437/10000000000) (72592437/10000000000) pt92.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (489263477/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907499511/5000000000) := sin_encl2 _ (3627/2048) (iadd (489263477/500000000) (4907499511/5000000000) (imul_nn (4899999927/5000000000) (2450067177/2500000000) pt92.2 hd7.1 (by norm_num)) (imul_nx (-7365157/5000000000) (7365157/5000000000) pt92.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-412248711/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-479001031/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (489263477/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4907499511/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-779077129/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-356627593/5000000000) := imul_px (-779077129/10000000000) (-356627593/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3642682269/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (741944467/2000000000) := imul_nn (3642682269/10000000000) (741944467/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1329153171/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1716090579/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4191130233/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1144881891/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (23545516576430196023/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (23545516576430196023/819200000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (946153/262144) (950295/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (463/128) (2071/262144) (by norm_num) hx8
  have hc8r : (-4463188897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853755133/10000000000) := cos_encl2 _ (463/128) (isub (-4463188897/5000000000) (-8853755133/10000000000) (imul_py (-4445102591/5000000000) (-1777985549/2000000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-9043153/2500000000) (9043153/2500000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4648908327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4508295963/10000000000) := sin_encl2 _ (463/128) (iadd (-4648908327/10000000000) (-4508295963/10000000000) (imul_py (-4578673589/10000000000) (-4578530701/10000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-35117369/5000000000) (35117369/5000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4463188897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853755133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4648908327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4508295963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3155952411/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1539915593/5000000000) := imul_px (-3155952411/10000000000) (-1539915593/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1643637967/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-196029683/1250000000) := imul_px (-1643637967/10000000000) (-196029683/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-45669981/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1363740607/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1273746133/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (30112901/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (6219793472291855183/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (6219793472291855183/204800000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1372909/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10743/2048) (2195/262144) (by norm_num) hx9
  have hc9r : (5010772553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155167861/10000000000) := cos_encl2 _ (10743/2048) (isub (5010772553/10000000000) (5155167861/10000000000) (imul_nn (5082881111/10000000000) (5083059303/10000000000) pt94.1 hd9.1 (by norm_num)) (imul_nx (-36054279/5000000000) (36054279/5000000000) pt94.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-432716373/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8568902007/10000000000) := sin_encl2 _ (10743/2048) (iadd (-432716373/500000000) (-8568902007/10000000000) (imul_py (-107647071/125000000) (-8611463787/10000000000) pt94.2 hd9.1 (by norm_num)) (imul_px (-2128089/500000000) (2128089/500000000) pt94.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5010772553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155167861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-432716373/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8568902007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (820915077/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1718390107/10000000000) := imul_nn (820915077/5000000000) (1718390107/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-721194299/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2807687149/10000000000) := imul_px (-721194299/2500000000) (-2807687149/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-92484543/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (709299/20000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-33728493/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (203602951/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (2607217100796098453/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (2607217100796098453/81920000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (429919/1048576) (448673/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (429/1024) (9377/1048576) (by norm_num) hx10
  have hc10r : (4549220693/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9171563187/10000000000) := cos_encl2 _ (429/1024) (isub (4549220693/5000000000) (9171563187/10000000000) (imul_nn (182696393/200000000) (9135184923/10000000000) pt95.1 hd10.1 (by norm_num)) (imul_px (-4547283/1250000000) (4547283/1250000000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (996529257/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037416093/2500000000) := sin_encl2 _ (429/1024) (iadd (996529257/2500000000) (1037416093/2500000000) (imul_nn (406780937/1000000000) (406797203/1000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-40846171/5000000000) (40846171/5000000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4549220693/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9171563187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (996529257/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1037416093/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (353235443/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (580060857/2000000000) := imul_nn (353235443/1250000000) (580060857/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1238047489/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (164029963/1250000000) := imul_nn (1238047489/10000000000) (164029963/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1320457229/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (650990757/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (900762559/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (303168531/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (13575684086942672591/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (13575684086942672591/409600000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (905783/524288) (915401/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3557/2048) (4809/524288) (by norm_num) hx11
  have hc11r : (-871523959/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-390512993/2500000000) := cos_encl2 _ (3557/2048) (isub (-871523959/5000000000) (-390512993/2500000000) (imul_py (-330516941/2000000000) (-330503037/2000000000) pt96.1 hd11.1 (by norm_num)) (imul_px (-90463213/10000000000) (90463213/10000000000) pt96.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4923464899/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (308676911/312500000) := sin_encl2 _ (3557/2048) (iadd (4923464899/5000000000) (308676911/312500000) (imul_nn (308190251/312500000) (4931251459/5000000000) pt96.2 hd11.1 (by norm_num)) (imul_nx (-7579117/5000000000) (7579117/5000000000) pt96.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-871523959/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-390512993/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4923464899/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (308676911/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-262774467/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-462235179/10000000000) := imul_px (-262774467/5000000000) (-462235179/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2913857827/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (29782281/100000000) := imul_nn (2913857827/10000000000) (29782281/100000000) hp11 hs11 (by norm_num)
  have hS11 : (528841381/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1396359303/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1907310193/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (898814151/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (28136597995538914349/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (28136597995538914349/819200000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3072855/1048576) (3092649/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6021/2048) (9897/1048576) (by norm_num) hx12
  have hc12r : (-2454069013/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889015669/5000000000) := cos_encl2 _ (6021/2048) (isub (-2454069013/2500000000) (-4889015669/5000000000) (imul_py (-9797371897/10000000000) (-9796935493/10000000000) pt97.1 hd12.1 (by norm_num)) (imul_px (-3780831/2000000000) (3780831/2000000000) pt97.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (955156031/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (419069311/2000000000) := sin_encl2 _ (6021/2048) (iadd (955156031/5000000000) (419069311/2000000000) (imul_nn (2002784701/10000000000) (500718479/2500000000) pt97.2 hd12.1 (by norm_num)) (imul_nx (-92472639/10000000000) (92472639/10000000000) pt97.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2454069013/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4889015669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (955156031/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (419069311/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-566743303/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2768403793/10000000000) := imul_px (-566743303/2000000000) (-2768403793/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (270428421/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (604874813/10000000000) := imul_nn (270428421/5000000000) (604874813/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-718350991/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (24314813/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1088869307/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (159342049/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (29042921574526362477/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (29042921574526362477/819200000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1058143/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8287/2048) (2593/262144) (by norm_num) hx13
  have hc13r : (-6256251931/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3050198097/5000000000) := cos_encl2 _ (8287/2048) (isub (-6256251931/10000000000) (-3050198097/5000000000) (imul_py (-772309399/1250000000) (-6178172933/10000000000) pt98.1 hd13.1 (by norm_num)) (imul_nx (-77776739/10000000000) (77776739/10000000000) pt98.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7924093803/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7801480237/10000000000) := sin_encl2 _ (8287/2048) (iadd (-7924093803/10000000000) (-7801480237/10000000000) (imul_py (-7862979353/10000000000) (-7862594687/10000000000) pt98.2 hd13.1 (by norm_num)) (imul_nx (-1222289/200000000) (1222289/200000000) pt98.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6256251931/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3050198097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7924093803/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7801480237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-867586509/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-331675547/2000000000) := imul_px (-867586509/5000000000) (-331675547/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2197749373/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1060406629/5000000000) := imul_px (-2197749373/10000000000) (-1060406629/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2453524009/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-817031461/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (431545571/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (297813231/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (373525576790286817/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (373525576790286817/10240000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1326757/262144) (1332059/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (5193/1024) (2651/262144) (by norm_num) hx14
  have hc14r : (3417582351/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1803565129/5000000000) := cos_encl2 _ (5193/1024) (isub (3417582351/10000000000) (1803565129/5000000000) (imul_nn (3512266501/10000000000) (878111527/2500000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-1893683/200000000) (1893683/200000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2349589459/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9326838007/10000000000) := sin_encl2 _ (5193/1024) (iadd (-2349589459/2500000000) (-9326838007/10000000000) (imul_py (-4681418651/5000000000) (-9362358541/10000000000) pt99.2 hd14.1 (by norm_num)) (imul_px (-17760267/5000000000) (17760267/5000000000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3417582351/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1803565129/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2349589459/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9326838007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (894747677/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (120505829/1250000000) := imul_nn (894747677/10000000000) (120505829/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2511818141/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1220916687/5000000000) := imul_px (-2511818141/10000000000) (-1220916687/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-389694083/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-67001629/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-177045143/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (67037367/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp82 rp83 h1 h2
  have hx15r : (30663252427069691533/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (30663252427069691533/819200000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6306661/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12339/2048) (10907/1048576) (by norm_num) hx15
  have hc15r : (9641208487/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4847433939/5000000000) := cos_encl2 _ (12339/2048) (isub (9641208487/10000000000) (4847433939/5000000000) (imul_nn (1208472083/1250000000) (9668299701/10000000000) pt100.1 hd15.1 (by norm_num)) (imul_nx (-26568177/10000000000) (26568177/10000000000) pt100.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-165923467/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2453503287/10000000000) := sin_encl2 _ (12339/2048) (iadd (-165923467/625000000) (-2453503287/10000000000) (imul_py (-2554208469/10000000000) (-255407029/1000000000) pt100.2 hd15.1 (by norm_num)) (imul_px (-100567003/10000000000) (100567003/10000000000) pt100.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9641208487/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4847433939/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-165923467/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2453503287/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2437234749/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1251602771/5000000000) := imul_nn (2437234749/10000000000) (1251602771/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-171365117/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-31011483/500000000) := imul_px (-171365117/2500000000) (-31011483/500000000) hp15 hs15 (by norm_num)
  have hS15 : (878458417/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (458297313/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-519775377/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-20982681/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (15697011050955203983/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (15697011050955203983/409600000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (81745/131072) (84527/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1299/2048) (1391/131072) (by norm_num) hx16
  have hc16r : (3995829383/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (811789063/1000000000) := cos_encl2 _ (1299/2048) (isub (3995829383/5000000000) (811789063/1000000000) (imul_nn (8054547899/10000000000) (8055001497/10000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-62889133/10000000000) (62889133/10000000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2920069191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6011439301/10000000000) := sin_encl2 _ (1299/2048) (iadd (2920069191/5000000000) (6011439301/10000000000) (imul_nn (1481405497/2500000000) (1185191139/2000000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-42741803/5000000000) (42741803/5000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3995829383/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (811789063/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2920069191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6011439301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (977551103/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1014736813/5000000000) := imul_nn (977551103/5000000000) (1014736813/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1428748119/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (751430271/5000000000) := imul_nn (1428748119/10000000000) (751430271/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2833560623/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1931331439/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (77839473/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (709464909/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp103 rp104 h1 h2
  have hx17r : (8020118673684472537/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (8020118673684472537/204800000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1532243/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3015/2048) (11437/1048576) (by norm_num) hx17
  have hc17r : (876085103/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093226999/10000000000) := cos_encl2 _ (3015/2048) (isub (876085103/10000000000) (1093226999/10000000000) (imul_nn (246156691/2500000000) (492342669/5000000000) pt102.1 hd17.1 (by norm_num)) (imul_px (-108541661/10000000000) (108541661/10000000000) pt102.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9940069573/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1245267723/1250000000) := sin_encl2 _ (3015/2048) (iadd (9940069573/10000000000) (1245267723/1250000000) (imul_nn (9950809707/10000000000) (199028033/200000000) pt102.2 hd17.1 (by norm_num)) (imul_px (-5370067/5000000000) (5370067/5000000000) pt102.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (876085103/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1093226999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9940069573/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1245267723/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (8313209/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (66286663/2500000000) := imul_nn (8313209/400000000) (66286663/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (235804363/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (151010983/625000000) := imul_nn (235804363/1000000000) (151010983/625000000) hp17 hs17 (by norm_num)
  have hS17 : (11880433/39062500) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (412780953/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (549448199/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1917552773/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-412780953/2000000000) (-748467279/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (7594484811/2000000000) (53037936709/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (141324553/400000000) (1126873271/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (7888326623/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (11209699047/2000000000) := iadd (7888326623/2000000000) (11209699047/2000000000) (iadd (3590851929/1000000000) (51541002151/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (42038169643/10000000000) (28542956377/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1917552773/10000000000) (-1352157677/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (4008674171/1000000000) (2567186711/625000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (289417493/1250000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (18916723817/10000000000) := isub (289417493/1250000000) (18916723817/10000000000) (isub (1084758183/250000000) (59003465527/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-66286663/5000000000) (-51145719/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (16296464857/5000000000) (33414719309/10000000000) hT hi17 (by norm_num)
  have hY := iadd (8115089097/2500000000) (33312427871/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (574526767/2000000000) (1833434723/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-151010983/1250000000) (-1160599599/10000000000) hM hi17 (by norm_num)
  have hYI := isub (2016616717/5000000000) (487495731/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-478778653741/2500000000) (-382588743329/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1080436707/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-12694655709/2500000000) (-2484797019/625000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (52210499/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-12694655709/2500000000) (-19617323657/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (14323709/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-231362672451/5000000000) (-225540237279/5000000000) hw hi17 (by norm_num)
  have hZI := isub (225540237279/5000000000) (231391319869/5000000000) g3 g4 (by norm_num)
  have hPR2 : (22536504361/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (39625990339/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (417808017/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4792162363/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22536504361/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (417808017/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (28323/2048) (4069075/16777216) (22536504361/10000000000) (417808017/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (56615/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (56615/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3924252762745161691/409600000000000000) := imul_nn (2451315004046953011/256000000000000000) (3924252762745161691/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (863047/262144) (864441/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1687/512) (697/262144) (by norm_num) hx2
  have hc2r : (-9886741697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9878585103/10000000000) := cos_encl2 _ (1687/512) (isub (-9886741697/10000000000) (-9878585103/10000000000) (imul_py (-9882680867/10000000000) (-9882645933/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-406083/1000000000) (406083/1000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-388391967/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-750504727/5000000000) := sin_encl2 _ (1687/512) (iadd (-388391967/2500000000) (-750504727/5000000000) (imul_py (-1527291361/10000000000) (-1527285961/10000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-26276507/10000000000) (26276507/10000000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9886741697/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9878585103/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-388391967/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-750504727/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6953228159/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1381993731/2000000000) := imul_px (-6953228159/10000000000) (-1381993731/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-546302927/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1049940671/10000000000) := imul_px (-546302927/5000000000) (-1049940671/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3046771841/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (618006269/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-546302927/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1049940671/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12439586944599075677/819200000000000000) := imul_nn (3885242358871474997/256000000000000000) (12439586944599075677/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (684289/262144) (686591/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5355/2048) (1151/262144) (by norm_num) hx3
  have hc3r : (-4333023217/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4310904593/5000000000) := cos_encl2 _ (5355/2048) (isub (-4333023217/5000000000) (-4310904593/5000000000) (imul_py (-8643969471/10000000000) (-8643886149/10000000000) pt45.1 hd3.1 (by norm_num)) (imul_px (-22076963/10000000000) (22076963/10000000000) pt45.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4990098529/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5066053437/10000000000) := sin_encl2 _ (5355/2048) (iadd (4990098529/10000000000) (5066053437/10000000000) (imul_nn (5028051749/10000000000) (5028100217/10000000000) pt45.2 hd3.1 (by norm_num)) (imul_nx (-1897661/500000000) (1897661/500000000) pt45.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4333023217/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4310904593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4990098529/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5066053437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1240146571/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4893083773/10000000000) := imul_px (-1240146571/2500000000) (-4893083773/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (708000189/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2899891593/10000000000) := imul_nn (708000189/2500000000) (2899891593/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1913814443/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-450763107/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (869697451/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (924975461/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (784850552548529597/40960000000000000) := imul_nn (4902630008097194967/256000000000000000) (784850552548529597/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (163547/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (157/512) (2779/524288) (by norm_num) hx4
  have hc4r : (9517396047/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9549530039/10000000000) := cos_encl2 _ (157/512) (isub (9517396047/10000000000) (9549530039/10000000000) (imul_nn (119167451/125000000) (4766765003/5000000000) pt48.1 hd4.1 (by norm_num)) (imul_px (-16000033/10000000000) (16000033/10000000000) pt48.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (593600333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3069109441/10000000000) := sin_encl2 _ (157/512) (iadd (593600333/2000000000) (3069109441/10000000000) (imul_nn (60370687/200000000) (754644189/2500000000) pt48.2 hd4.1 (by norm_num)) (imul_px (-10106537/2000000000) (10106537/2000000000) pt48.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9517396047/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9549530039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (593600333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3069109441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (116418189/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4723333007/10000000000) := imul_nn (116418189/250000000) (4723333007/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (58088053/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (759012531/5000000000) := imul_nn (58088053/400000000) (759012531/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2742913117/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2920280579/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3191596227/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (210498499/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1822366548250139177/81920000000000000) := imul_nn (11383554354639790191/512000000000000000) (1822366548250139177/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548325/1048576) (3561307/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6943/2048) (6491/1048576) (by norm_num) hx5
  have hc5r : (-1941588739/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1209662821/1250000000) := cos_encl2 _ (6943/2048) (isub (-1941588739/2000000000) (-1209662821/1250000000) (imul_py (-2423178997/2500000000) (-387701211/400000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-15227707/10000000000) (15227707/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1259965531/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149992643/625000000) := sin_encl2 _ (6943/2048) (iadd (-1259965531/5000000000) (-149992643/625000000) (imul_py (-1229965121/5000000000) (-614970777/2500000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-3000041/500000000) (3000041/500000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1941588739/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1209662821/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1259965531/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-149992643/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2143639363/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4220343233/10000000000) := imul_px (-2143639363/5000000000) (-4220343233/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-34777083/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1046606417/10000000000) := imul_px (-34777083/312500000) (-1046606417/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1544365609/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-650031327/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2078729571/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2321369567/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4057618494015868847/163840000000000000) := imul_nn (12673114725843426833/512000000000000000) (4057618494015868847/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6188877/1048576) (6203571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6051/1024) (7347/1048576) (by norm_num) hx6
  have hc6r : (928288669/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4667156167/5000000000) := cos_encl2 _ (6051/1024) (isub (928288669/1000000000) (4667156167/5000000000) (imul_nn (9308485263/10000000000) (9308713761/10000000000) pt54.1 hd6.1 (by norm_num)) (imul_nx (-25598573/10000000000) (25598573/10000000000) pt54.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-232418347/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-44851977/125000000) := sin_encl2 _ (6051/1024) (iadd (-232418347/625000000) (-44851977/125000000) (imul_py (-3653470697/10000000000) (-730676203/2000000000) pt54.2 hd6.1 (by norm_num)) (imul_px (-13044571/2000000000) (13044571/2000000000) pt54.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (928288669/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4667156167/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-232418347/625000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-44851977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3685094791/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3757747029/10000000000) := imul_nn (3685094791/10000000000) (3757747029/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-59881903/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1424417143/10000000000) := imul_px (-59881903/400000000) (-1424417143/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1070364591/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (786459/3200000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (145420499/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (112119053/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5508385154440849473/204800000000000000) := imul_nn (13763422484261622667/512000000000000000) (5508385154440849473/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1849431/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3597/2048) (7767/1048576) (by norm_num) hx7
  have hc7r : (-1917684691/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-886016621/5000000000) := cos_encl2 _ (3597/2048) (isub (-1917684691/10000000000) (-886016621/5000000000) (imul_py (-1844884273/10000000000) (-92241683/500000000) pt57.1 hd7.1 (by norm_num)) (imul_px (-36400209/5000000000) (36400209/5000000000) pt57.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9814411831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460503067/2500000000) := sin_encl2 _ (3597/2048) (iadd (9814411831/10000000000) (2460503067/2500000000) (imul_nn (9828077237/10000000000) (4914173431/5000000000) pt57.2 hd7.1 (by norm_num)) (imul_nx (-6832703/5000000000) (6832703/5000000000) pt57.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1917684691/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-886016621/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9814411831/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2460503067/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-71388137/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-649707723/10000000000) := imul_px (-71388137/1000000000) (-649707723/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (899602081/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (732761671/2000000000) := imul_nn (899602081/2500000000) (732761671/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (356711953/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (451994163/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (52251129/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4560760779/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23545516576450871821/819200000000000000) := imul_nn (14707890024294866773/512000000000000000) (23545516576450871821/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1892429/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (461/128) (4173/524288) (by norm_num) hx8
  have hc8r : (-4497996071/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8925041697/10000000000) := cos_encl2 _ (461/128) (isub (-4497996071/5000000000) (-8925041697/10000000000) (imul_py (-4480329419/5000000000) (-8960375001/10000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-4416663/1250000000) (4416663/1250000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2255266019/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367749097/10000000000) := sin_encl2 _ (461/128) (iadd (-2255266019/5000000000) (-4367749097/10000000000) (imul_py (-1109802719/2500000000) (-4439070259/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-35660581/5000000000) (35660581/5000000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4497996071/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8925041697/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2255266019/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367749097/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1564655927/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1527299841/5000000000) := imul_px (-1564655927/5000000000) (-1527299841/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-784508321/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-298972833/2000000000) := imul_px (-784508321/5000000000) (-298972833/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-851232021/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-124662303/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1305536839/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1532948307/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24879173889188107853/819200000000000000) := imul_nn (3885242358873115933/128000000000000000) (24879173889188107853/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5474257/1048576) (5491759/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10709/2048) (8751/1048576) (by norm_num) hx9
  have hc9r : (2433329961/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (626495169/1250000000) := cos_encl2 _ (10709/2048) (isub (2433329961/5000000000) (626495169/1250000000) (imul_nn (493922463/1000000000) (1234849161/2500000000) pt63.1 hd9.1 (by norm_num)) (imul_nx (-18141177/2500000000) (18141177/2500000000) pt63.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1747236811/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8653436757/10000000000) := sin_encl2 _ (10709/2048) (iadd (-1747236811/2000000000) (-8653436757/10000000000) (imul_py (-4347480903/5000000000) (-4347329503/5000000000) pt63.2 hd9.1 (by norm_num)) (imul_px (-41222249/10000000000) (41222249/10000000000) pt63.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433329961/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (626495169/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1747236811/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8653436757/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (78373551/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1642221171/10000000000) := imul_nn (78373551/500000000) (1642221171/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2862501403/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2787129481/10000000000) := imul_px (-2862501403/10000000000) (-2787129481/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-67496511/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (395598141/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-10057109/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (278767133/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13036085503990841487/409600000000000000) := imul_nn (1628618436274026703/51200000000000000) (13036085503990841487/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (430637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (823/2048) (9261/1048576) (by norm_num) hx10
  have hc10r : (4584232691/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (369516511/400000000) := cos_encl2 _ (823/2048) (isub (4584232691/5000000000) (369516511/400000000) (imul_nn (9203009603/10000000000) (4601684277/5000000000) pt66.1 hd10.1 (by norm_num)) (imul_px (-34544221/10000000000) (34544221/10000000000) pt66.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (3829830213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3992550657/10000000000) := sin_encl2 _ (823/2048) (iadd (3829830213/10000000000) (3992550657/10000000000) (imul_nn (3911114161/10000000000) (3911266709/10000000000) pt66.2 hd10.1 (by norm_num)) (imul_px (-20320987/2500000000) (20320987/2500000000) pt66.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4584232691/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (369516511/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (3829830213/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3992550657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2796864551/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (358650587/1250000000) := imul_nn (2796864551/10000000000) (358650587/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1168299809/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (12400469/100000000) := imul_nn (1168299809/10000000000) (12400469/100000000) hp10 hs10 (by norm_num)
  have hS10 : (2661871529/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3264802837/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (229218021/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1518814033/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27151368173906054949/819200000000000000) := imul_nn (8480156632248125341/256000000000000000) (27151368173906054949/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (448177/262144) (452943/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (55/32) (2383/262144) (by norm_num) hx11
  have hc11r : (-1564055813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384172723/10000000000) := cos_encl2 _ (55/32) (isub (-1564055813/10000000000) (-1384172723/10000000000) (imul_py (-1474144723/10000000000) (-1474083813/10000000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-8991109/1000000000) (8991109/1000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4938469401/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2476037167/2500000000) := sin_encl2 _ (55/32) (iadd (4938469401/5000000000) (2476037167/2500000000) (imul_nn (4945169701/5000000000) (2472687017/2500000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-67003/50000000) (67003/50000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1564055813/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384172723/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4938469401/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2476037167/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-231414307/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-401996221/10000000000) := imul_px (-231414307/5000000000) (-401996221/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (286849467/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1465396361/5000000000) := imul_nn (286849467/1000000000) (1465396361/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (439808583/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (357850827/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1892683377/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (889921351/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28136597995559635439/819200000000000000) := imul_nn (17575744733943896599/512000000000000000) (28136597995559635439/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526351/524288) (1536433/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2991/1024) (5041/524288) (by norm_num) hx12
  have hc12r : (-9778504949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9735958339/10000000000) := cos_encl2 _ (2991/1024) (isub (-9778504949/10000000000) (-9735958339/10000000000) (imul_py (-9757457157/10000000000) (-9757006131/10000000000) pt72.1 hd12.1 (by norm_num)) (imul_px (-1315487/625000000) (1315487/625000000) pt72.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (419030389/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2282887951/10000000000) := sin_encl2 _ (2991/1024) (iadd (419030389/2000000000) (2282887951/10000000000) (imul_nn (1094484677/5000000000) (1094535271/5000000000) pt72.2 hd12.1 (by norm_num)) (imul_nx (-93817409/10000000000) (93817409/10000000000) pt72.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9778504949/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9735958339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (419030389/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2282887951/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-865169/3125000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1351747611/5000000000) := imul_px (-865169/3125000) (-1351747611/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (581784871/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (323171511/5000000000) := imul_nn (581784871/10000000000) (323171511/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-113899577/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (79655697/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (34937213/80000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5095949777/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2904292157454709489/81920000000000000) := imul_nn (18141886805318816727/512000000000000000) (2904292157454709489/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4212593/1048576) (4233359/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1031/256) (10383/1048576) (by norm_num) hx13
  have hc13r : (-3201880263/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6250090053/10000000000) := cos_encl2 _ (1031/256) (isub (-3201880263/5000000000) (-6250090053/10000000000) (imul_py (-3163540191/5000000000) (-6326770197/10000000000) pt75.1 hd13.1 (by norm_num)) (imul_nx (-4792509/625000000) (4792509/625000000) pt75.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-487909691/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1536174781/2000000000) := sin_encl2 _ (1031/256) (iadd (-487909691/625000000) (-1536174781/2000000000) (imul_py (-7743904303/10000000000) (-3871762329/5000000000) pt75.2 hd13.1 (by norm_num)) (imul_nx (-62650753/10000000000) (62650753/10000000000) pt75.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3201880263/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6250090053/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-487909691/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1536174781/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-870424247/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1665363241/10000000000) := imul_px (-870424247/5000000000) (-1665363241/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2122195163/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2046601721/10000000000) := imul_px (-2122195163/10000000000) (-2046601721/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2310346379/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1506051847/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1122478231/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (381168507/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3735255767905461137/102400000000000000) := imul_nn (233325656154526067/6400000000000000) (3735255767905461137/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5286085/1048576) (5307195/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10345/2048) (10555/1048576) (by norm_num) hx14
  have hc14r : (1614605623/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1709625343/5000000000) := cos_encl2 _ (10345/2048) (isub (1614605623/5000000000) (1709625343/5000000000) (imul_nn (831036689/2500000000) (415539397/1250000000) pt78.1 hd14.1 (by norm_num)) (imul_nx (-9493551/1000000000) (9493551/1000000000) pt78.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9464736631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587333343/625000000) := sin_encl2 _ (10345/2048) (iadd (-9464736631/10000000000) (-587333343/625000000) (imul_py (-4715636983/5000000000) (-9430796153/10000000000) pt78.2 hd14.1 (by norm_num)) (imul_px (-6692533/2000000000) (6692533/2000000000) pt78.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1614605623/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1709625343/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9464736631/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-587333343/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (207044641/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (895185479/10000000000) := imul_nn (207044641/2500000000) (895185479/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-309742381/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2410083939/10000000000) := imul_px (-309742381/1250000000) (-2410083939/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-296433563/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9544787/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-116491293/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (639264117/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp131 rp132 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (119778329793322057/3200000000000000) := imul_nn (19154039072389289783/512000000000000000) (119778329793322057/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (785643/131072) (788373/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (12297/2048) (1365/131072) (by norm_num) hx15
  have hc15r : (9584708809/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9642548087/10000000000) := cos_encl2 _ (12297/2048) (isub (9584708809/10000000000) (9642548087/10000000000) (imul_nn (9613367781/10000000000) (1922777823/2000000000) pt81.1 hd15.1 (by norm_num)) (imul_nx (-7164743/2500000000) (7164743/2500000000) pt81.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-356506673/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-530332739/2000000000) := sin_encl2 _ (12297/2048) (iadd (-356506673/1250000000) (-530332739/2000000000) (imul_py (-550386631/2000000000) (-687945981/2500000000) pt81.2 hd15.1 (by norm_num)) (imul_px (-100120229/10000000000) (100120229/10000000000) pt81.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9584708809/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9642548087/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-356506673/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-530332739/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (593057291/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1218788133/5000000000) := imul_nn (593057291/2500000000) (1218788133/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-360490691/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-164072641/2500000000) := imul_px (-360490691/5000000000) (-164072641/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (890061349/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (913354949/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-14905687/156250000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-17026447/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp133 rp134 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7848505525482793587/204800000000000000) := imul_nn (9805260016197664733/256000000000000000) (7848505525482793587/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (157989/262144) (163547/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (157/256) (2779/262144) (by norm_num) hx16
  have hc16r : (1014520581/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (823865359/1000000000) := cos_encl2 _ (157/256) (isub (1014520581/1250000000) (823865359/1000000000) (imul_nn (8177179363/10000000000) (65421111/80000000) pt84.1 hd16.1 (by norm_num)) (imul_px (-12202943/2000000000) (12202943/2000000000) pt84.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (708565437/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5842229923/10000000000) := sin_encl2 _ (157/256) (iadd (708565437/1250000000) (5842229923/10000000000) (imul_nn (1438803751/2500000000) (1151107683/2000000000) pt84.2 hd16.1 (by norm_num)) (imul_px (-21672877/2500000000) (21672877/2500000000) pt84.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1014520581/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (823865359/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (708565437/1250000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5842229923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (971507687/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2015530181/10000000000) := imul_nn (971507687/5000000000) (2015530181/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (678524203/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (714630771/5000000000) := imul_nn (678524203/5000000000) (714630771/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2833076723/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3842240079/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (201542219/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (282447019/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1891102539/10000000000) (-1372271537/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2784195537/5000000000) (780797753/400000000) hT hI16 (by norm_num)
  have e3 := icmul (971507687/312500000) (2015530181/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (34765534519/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (3149759699/625000000) := iadd (34765534519/10000000000) (3149759699/625000000) (iadd (735457707/2000000000) (567114759/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39137405589/10000000000) (53107524921/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-695084461/10000000000) (-24405503/1250000000) hM hI16 (by norm_num)
  have f3 := icmul (678524203/312500000) (714630771/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (16464464941/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (16044917443/5000000000) := isub (16464464941/10000000000) (16044917443/5000000000) (isub (39332649613/10000000000) (26901304691/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-992018761/10000000000) (-941148071/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (18746881593/10000000000) (19755283741/10000000000) hT hi16 (by norm_num)
  have hY := iadd (1109678927/625000000) (1881413567/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5368338961/2000000000) (5571740293/2000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-351732333/5000000000) (-657320321/10000000000) hM hi16 (by norm_num)
  have hYI := isub (13749507563/5000000000) (28562166131/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1913020620943/10000000000) (-1866065301/9765625) hm hsq (by norm_num)
  have hwi := imul_nn (21585083/100000000) (2159690857/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-385575079839/10000000000) (-185640630719/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (36615003/1250000000) (617352617/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-77056431963/2000000000) (-370663908821/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (419401481/10000000000) (870584421/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-273420680257/10000000000) (-129655856241/5000000000) hw hi16 (by norm_num)
  have hZI := isub (259731113963/10000000000) (137145632339/5000000000) g3 g4 (by norm_num)
  have hPR2 : (729743399/312500000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (39588182577/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3536148093/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (988446383/500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (729743399/312500000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3536148093/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (65/128) (33/64) (56615/4096) (4104431/16777216) (729743399/312500000) (3536148093/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56615/4096) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56615/4096) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (3924252762734857761/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (3924252762734857761/409600000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3457689/1048576) (3463527/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6759/2048) (2919/1048576) (by norm_num) hx2
  have hc2r : (-987873447/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1233737191/1250000000) := cos_encl2 _ (6759/2048) (isub (-987873447/1000000000) (-1233737191/1250000000) (imul_py (-987433513/1000000000) (-2468574217/2500000000) pt87.1 hd2.1 (by norm_num)) (imul_nx (-219967/500000000) (219967/500000000) pt87.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-401959453/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-62114233/400000000) := sin_encl2 _ (6759/2048) (iadd (-401959453/2500000000) (-62114233/400000000) (imul_py (-1580349881/10000000000) (-395085939/2500000000) pt87.2 hd2.1 (by norm_num)) (imul_nx (-27487931/10000000000) (27487931/10000000000) pt87.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-987873447/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1233737191/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-401959453/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-62114233/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6947596771/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3451945893/5000000000) := imul_px (-6947596771/10000000000) (-3451945893/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1130773261/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-543103337/5000000000) := imul_px (-1130773261/10000000000) (-543103337/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3052403229/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1548054107/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1130773261/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-543103337/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (6219793472289228247/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (6219793472289228247/409600000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2745875/1048576) (2755053/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1343/512) (4589/1048576) (by norm_num) hx3
  have hc3r : (-4353549311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663634913/10000000000) := cos_encl2 _ (1343/512) (isub (-4353549311/5000000000) (-8663634913/10000000000) (imul_py (-2171352089/2500000000) (-8685325179/10000000000) pt88.1 hd3.1 (by norm_num)) (imul_px (-10845133/5000000000) (10845133/5000000000) pt88.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1229529433/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497093519/5000000000) := sin_encl2 _ (1343/512) (iadd (1229529433/2500000000) (2497093519/5000000000) (imul_nn (4956128653/10000000000) (4956176117/10000000000) pt88.2 hd3.1 (by norm_num)) (imul_nx (-38010921/10000000000) (38010921/10000000000) pt88.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4353549311/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8663634913/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1229529433/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2497093519/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2492042613/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2458410439/5000000000) := imul_px (-2492042613/5000000000) (-2458410439/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (111645997/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1429377047/5000000000) := imul_nn (111645997/400000000) (1429377047/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1931681997/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-227589083/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (207547083/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (88627371/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (7848505525474980717/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (7848505525474980717/409600000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (81647/262144) (84497/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (649/2048) (1425/262144) (by norm_num) hx4
  have hc4r : (9484997431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9519016497/10000000000) := cos_encl2 _ (649/2048) (isub (9484997431/10000000000) (9519016497/10000000000) (imul_nn (74233881/78125000) (237551929/250000000) pt89.1 hd4.1 (by norm_num)) (imul_px (-16939337/10000000000) (16939337/10000000000) pt89.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1532236739/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (395978129/1250000000) := sin_encl2 _ (649/2048) (iadd (1532236739/5000000000) (395978129/1250000000) (imul_nn (1558063117/5000000000) (779043069/2500000000) pt89.2 hd4.1 (by norm_num)) (imul_px (-12913189/2500000000) (12913189/2500000000) pt89.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9484997431/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9519016497/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1532236739/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (395978129/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2320437687/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4708240577/10000000000) := imul_nn (2320437687/5000000000) (4708240577/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1499403621/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1566851193/10000000000) := imul_nn (1499403621/10000000000) (1566851193/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2709193377/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2887527913/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (631956057/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3339398613/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (18223665482480749941/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (18223665482480749941/819200000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3561097/1048576) (3574135/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (871/256) (6519/1048576) (by norm_num) hx5
  have hc5r : (-9677993961/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9645751581/10000000000) := cos_encl2 _ (871/256) (isub (-9677993961/10000000000) (-9645751581/10000000000) (imul_py (-9661966133/10000000000) (-9661779409/10000000000) pt90.1 hd5.1 (by norm_num)) (imul_nx (-4006957/2500000000) (4006957/2500000000) pt90.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1319065893/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1258972509/5000000000) := sin_encl2 _ (871/256) (iadd (-1319065893/5000000000) (-1258972509/5000000000) (imul_py (-1289031657/5000000000) (-257801349/1000000000) pt90.2 hd5.1 (by norm_num)) (imul_nx (-7508559/1250000000) (7508559/1250000000) pt90.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9677993961/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9645751581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1319065893/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1258972509/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-85481043/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2103291807/5000000000) := imul_px (-85481043/200000000) (-2103291807/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1165067149/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1098094447/10000000000) := imul_px (-1165067149/10000000000) (-1098094447/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1564858773/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1319055701/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (124669571/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1120652083/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (20288092470058691083/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (20288092470058691083/819200000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3101665/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6065/1024) (3615/524288) (by norm_num) hx6
  have hc6r : (9333258501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691051547/5000000000) := cos_encl2 _ (6065/1024) (isub (9333258501/10000000000) (4691051547/5000000000) (imul_nn (374302783/400000000) (467889601/500000000) pt91.1 hd6.1 (by norm_num)) (imul_nx (-12155537/5000000000) (12155537/5000000000) pt91.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3590388231/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-86531481/250000000) := sin_encl2 _ (6065/1024) (iadd (-3590388231/10000000000) (-86531481/250000000) (imul_py (-3525865643/10000000000) (-881445457/2500000000) pt91.2 hd6.1 (by norm_num)) (imul_px (-16130647/2500000000) (16130647/2500000000) pt91.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9333258501/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691051547/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3590388231/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-86531481/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1852545627/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3776986323/10000000000) := imul_nn (1852545627/5000000000) (3776986323/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-5781581/40000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-34351029/250000000) := imul_px (-5781581/40000000) (-34351029/250000000) hp6 hs6 (by norm_num)
  have hS6 : (2140232481/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1228965311/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (274658943/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (433631503/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (22033540617742733417/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (22033540617742733417/819200000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1849257/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3627/2048) (7767/1048576) (by norm_num) hx7
  have hc7r : (-412248711/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-479001031/2500000000) := cos_encl2 _ (3627/2048) (isub (-412248711/2000000000) (-479001031/2500000000) (imul_py (-994325559/5000000000) (-1988596561/10000000000) pt92.1 hd7.1 (by norm_num)) (imul_px (-72592437/10000000000) (72592437/10000000000) pt92.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (489263477/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907499511/5000000000) := sin_encl2 _ (3627/2048) (iadd (489263477/500000000) (4907499511/5000000000) (imul_nn (4899999927/5000000000) (2450067177/2500000000) pt92.2 hd7.1 (by norm_num)) (imul_nx (-7365157/5000000000) (7365157/5000000000) pt92.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-412248711/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-479001031/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (489263477/500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4907499511/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-767322897/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-87811747/1250000000) := imul_px (-767322897/10000000000) (-87811747/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3587723439/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3653752347/10000000000) := imul_nn (3587723439/10000000000) (3653752347/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (85806849/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (877718323/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (165481653/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4521015353/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (23545516576430196023/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (23545516576430196023/819200000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (946153/262144) (950295/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (463/128) (2071/262144) (by norm_num) hx8
  have hc8r : (-4463188897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853755133/10000000000) := cos_encl2 _ (463/128) (isub (-4463188897/5000000000) (-8853755133/10000000000) (imul_py (-4445102591/5000000000) (-1777985549/2000000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-9043153/2500000000) (9043153/2500000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4648908327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4508295963/10000000000) := sin_encl2 _ (463/128) (iadd (-4648908327/10000000000) (-4508295963/10000000000) (imul_py (-4578673589/10000000000) (-4578530701/10000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-35117369/5000000000) (35117369/5000000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4463188897/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853755133/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4648908327/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4508295963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-310509607/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3030201823/10000000000) := imul_px (-310509607/1000000000) (-3030201823/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-323430339/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-308593279/2000000000) := imul_px (-323430339/2000000000) (-308593279/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-866093243/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1274765177/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (251988963/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1489024479/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (6219793472291855183/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (6219793472291855183/204800000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1372909/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10743/2048) (2195/262144) (by norm_num) hx9
  have hc9r : (5010772553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155167861/10000000000) := cos_encl2 _ (10743/2048) (isub (5010772553/10000000000) (5155167861/10000000000) (imul_nn (5082881111/10000000000) (5083059303/10000000000) pt94.1 hd9.1 (by norm_num)) (imul_nx (-36054279/5000000000) (36054279/5000000000) pt94.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-432716373/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8568902007/10000000000) := sin_encl2 _ (10743/2048) (iadd (-432716373/500000000) (-8568902007/10000000000) (imul_py (-107647071/125000000) (-8611463787/10000000000) pt94.2 hd9.1 (by norm_num)) (imul_px (-2128089/500000000) (2128089/500000000) pt94.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5010772553/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155167861/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-432716373/500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8568902007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (64555493/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (168914427/1000000000) := imul_nn (64555493/400000000) (168914427/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-35446003/125000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-275990223/1000000000) := imul_px (-35446003/125000000) (-275990223/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-118299161/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (414379093/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-31579061/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27268341/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (2607217100796098453/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (2607217100796098453/81920000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (429919/1048576) (448673/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (429/1024) (9377/1048576) (by norm_num) hx10
  have hc10r : (4549220693/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9171563187/10000000000) := cos_encl2 _ (429/1024) (isub (4549220693/5000000000) (9171563187/10000000000) (imul_nn (182696393/200000000) (9135184923/10000000000) pt95.1 hd10.1 (by norm_num)) (imul_px (-4547283/1250000000) (4547283/1250000000) pt95.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (996529257/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037416093/2500000000) := sin_encl2 _ (429/1024) (iadd (996529257/2500000000) (1037416093/2500000000) (imul_nn (406780937/1000000000) (406797203/1000000000) pt95.2 hd10.1 (by norm_num)) (imul_px (-40846171/5000000000) (40846171/5000000000) pt95.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4549220693/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9171563187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (996529257/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1037416093/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1387751773/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (178037323/625000000) := imul_nn (1387751773/5000000000) (178037323/625000000) hp10 hc10 (by norm_num)
  have hi10 : (607987757/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (161105609/1250000000) := imul_nn (607987757/5000000000) (161105609/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (531440877/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3262976261/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (112523113/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3767479/25000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (13575684086942672591/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (13575684086942672591/409600000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (905783/524288) (915401/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3557/2048) (4809/524288) (by norm_num) hx11
  have hc11r : (-871523959/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-390512993/2500000000) := cos_encl2 _ (3557/2048) (isub (-871523959/5000000000) (-390512993/2500000000) (imul_py (-330516941/2000000000) (-330503037/2000000000) pt96.1 hd11.1 (by norm_num)) (imul_px (-90463213/10000000000) (90463213/10000000000) pt96.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4923464899/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (308676911/312500000) := sin_encl2 _ (3557/2048) (iadd (4923464899/5000000000) (308676911/312500000) (imul_nn (308190251/312500000) (4931251459/5000000000) pt96.2 hd11.1 (by norm_num)) (imul_nx (-7579117/5000000000) (7579117/5000000000) pt96.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-871523959/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-390512993/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4923464899/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (308676911/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-515795181/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-453656527/10000000000) := imul_px (-515795181/10000000000) (-453656527/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2859779351/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (730738663/2500000000) := imul_nn (2859779351/10000000000) (730738663/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (535352301/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1404659867/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (751992851/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1107486563/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (28136597995538914349/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (28136597995538914349/819200000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3072855/1048576) (3092649/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6021/2048) (9897/1048576) (by norm_num) hx12
  have hc12r : (-2454069013/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889015669/5000000000) := cos_encl2 _ (6021/2048) (isub (-2454069013/2500000000) (-4889015669/5000000000) (imul_py (-9797371897/10000000000) (-9796935493/10000000000) pt97.1 hd12.1 (by norm_num)) (imul_px (-3780831/2000000000) (3780831/2000000000) pt97.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (955156031/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (419069311/2000000000) := sin_encl2 _ (6021/2048) (iadd (955156031/5000000000) (419069311/2000000000) (imul_nn (2002784701/10000000000) (500718479/2500000000) pt97.2 hd12.1 (by norm_num)) (imul_nx (-92472639/10000000000) (92472639/10000000000) pt97.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2454069013/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4889015669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (955156031/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (419069311/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2779234749/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1357589057/5000000000) := imul_px (-2779234749/10000000000) (-1357589057/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (530458261/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (296622667/5000000000) := imul_nn (530458261/10000000000) (296622667/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-127565109/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (4707081/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1072605629/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2511595793/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (29042921574526362477/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (29042921574526362477/819200000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1058143/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8287/2048) (2593/262144) (by norm_num) hx13
  have hc13r : (-6256251931/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3050198097/5000000000) := cos_encl2 _ (8287/2048) (isub (-6256251931/10000000000) (-3050198097/5000000000) (imul_py (-772309399/1250000000) (-6178172933/10000000000) pt98.1 hd13.1 (by norm_num)) (imul_nx (-77776739/10000000000) (77776739/10000000000) pt98.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7924093803/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7801480237/10000000000) := sin_encl2 _ (8287/2048) (iadd (-7924093803/10000000000) (-7801480237/10000000000) (imul_py (-7862979353/10000000000) (-7862594687/10000000000) pt98.2 hd13.1 (by norm_num)) (imul_nx (-1222289/200000000) (1222289/200000000) pt98.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6256251931/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3050198097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7924093803/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7801480237/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-8503743/50000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-25398073/156250000) := imul_px (-8503743/50000000) (-25398073/156250000) hp13 hc13 (by norm_num)
  have hi13 : (-2154147817/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1039368897/5000000000) := imul_px (-2154147817/10000000000) (-1039368897/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-467714829/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-382833763/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2136274699/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (92014181/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp129 rp130 h1 h2
  have hx14r : (373525576790286817/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (373525576790286817/10240000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1326757/262144) (1332059/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (5193/1024) (2651/262144) (by norm_num) hx14
  have hc14r : (3417582351/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1803565129/5000000000) := cos_encl2 _ (5193/1024) (isub (3417582351/10000000000) (1803565129/5000000000) (imul_nn (3512266501/10000000000) (878111527/2500000000) pt99.1 hd14.1 (by norm_num)) (imul_nx (-1893683/200000000) (1893683/200000000) pt99.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2349589459/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9326838007/10000000000) := sin_encl2 _ (5193/1024) (iadd (-2349589459/2500000000) (-9326838007/10000000000) (imul_py (-4681418651/5000000000) (-9362358541/10000000000) pt99.2 hd14.1 (by norm_num)) (imul_px (-17760267/5000000000) (17760267/5000000000) pt99.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3417582351/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1803565129/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2349589459/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9326838007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (109561137/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (184448/1953125) := imul_nn (109561137/1250000000) (184448/1953125) hp14 hc14 (by norm_num)
  have hi14 : (-1230280291/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2392004339/10000000000) := imul_px (-1230280291/5000000000) (-2392004339/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1462085049/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-146740323/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-324285883/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (552449453/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp131 rp132 h1 h2
  have hx15r : (30663252427069691533/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (30663252427069691533/819200000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6306661/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12339/2048) (10907/1048576) (by norm_num) hx15
  have hc15r : (9641208487/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4847433939/5000000000) := cos_encl2 _ (12339/2048) (isub (9641208487/10000000000) (4847433939/5000000000) (imul_nn (1208472083/1250000000) (9668299701/10000000000) pt100.1 hd15.1 (by norm_num)) (imul_nx (-26568177/10000000000) (26568177/10000000000) pt100.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-165923467/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2453503287/10000000000) := sin_encl2 _ (12339/2048) (iadd (-165923467/625000000) (-2453503287/10000000000) (imul_py (-2554208469/10000000000) (-255407029/1000000000) pt100.2 hd15.1 (by norm_num)) (imul_px (-100567003/10000000000) (100567003/10000000000) pt100.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9641208487/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4847433939/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-165923467/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2453503287/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (477242583/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (153175149/625000000) := imul_nn (477242583/2000000000) (153175149/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-671110751/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-607245579/10000000000) := imul_px (-671110751/10000000000) (-607245579/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (462063933/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (465960273/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-497698317/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-27398063/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp133 rp134 h1 h2
  have hx16r : (15697011050955203983/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (15697011050955203983/409600000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (81745/131072) (84527/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1299/2048) (1391/131072) (by norm_num) hx16
  have hc16r : (3995829383/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (811789063/1000000000) := cos_encl2 _ (1299/2048) (isub (3995829383/5000000000) (811789063/1000000000) (imul_nn (8054547899/10000000000) (8055001497/10000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-62889133/10000000000) (62889133/10000000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2920069191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6011439301/10000000000) := sin_encl2 _ (1299/2048) (iadd (2920069191/5000000000) (6011439301/10000000000) (imul_nn (1481405497/2500000000) (1185191139/2000000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-42741803/5000000000) (42741803/5000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3995829383/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (811789063/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2920069191/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6011439301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1913208581/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (39719727/200000000) := imul_nn (1913208581/10000000000) (39719727/200000000) hp16 hc16 (by norm_num)
  have hi16 : (174766641/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (735328729/5000000000) := imul_nn (174766641/1250000000) (735328729/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2837336447/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1924913721/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (201368247/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (353965333/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-378967389/2000000000) (-1374334841/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (695829059/1250000000) (9790390749/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1913208581/625000000) (39719727/12500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (34283132823/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (49982228257/10000000000) := iadd (34283132823/10000000000) (49982228257/10000000000) (iadd (3671795527/10000000000) (18206446657/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2451107833/625000000) (53241534493/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-2787477/40000000) (-195075489/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (174766641/78125000) (735328729/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15882281489/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (6313654739/2000000000) := isub (15882281489/10000000000) (6313654739/2000000000) (isub (39412800817/10000000000) (53938403743/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-977477657/10000000000) (-463355203/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (19325026133/10000000000) (4067717889/2000000000) hT hi16 (by norm_num)
  have hY := iadd (4586887119/2500000000) (19411879039/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2644441011/1000000000) (1716586041/625000000) hT hr16 (by norm_num)
  have v2 := imul_py (-361919609/5000000000) (-677220733/10000000000) hM hi16 (by norm_num)
  have hYI := isub (27121630843/10000000000) (14094607937/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1915113394261/10000000000) (-1912942495941/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (269961357/1250000000) (4321746827/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-380338905971/10000000000) (-365985799819/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (301953533/10000000000) (635580921/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-190018476219/5000000000) (-182675109449/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (413193907/10000000000) (858293021/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-281647579619/10000000000) (-267454827553/10000000000) hw hi16 (by norm_num)
  have hZI := isub (13393401073/500000000) (220707713/7812500) g3 g4 (by norm_num)
  have hPR2 : (903913367/400000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (4863198537/1250000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3182819497/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (4869710757/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (903913367/400000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3182819497/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (65/128) (33/64) (28323/2048) (4104431/16777216) (903913367/400000000) (3182819497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (56677/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (56677/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp43 rp44 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19642751376323194309/2048000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (19642751376323194309/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462763/1048576) (3468693/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6769/2048) (2965/1048576) (by norm_num) hx2
  have hc2r : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232732063/1250000000) := cos_encl2 _ (6769/2048) (isub (-4935552923/5000000000) (-1232732063/1250000000) (imul_py (-4933250449/5000000000) (-2466615363/2500000000) pt135.1 hd2.1 (by norm_num)) (imul_nx (-1151237/2500000000) (1151237/2500000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160063991/1000000000) := sin_encl2 _ (6769/2048) (iadd (-828222167/5000000000) (-160063991/1000000000) (imul_py (-814272689/5000000000) (-814269433/5000000000) pt135.2 hd2.1 (by norm_num)) (imul_nx (-6974739/2500000000) (6974739/2500000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232732063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-160063991/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-872490941/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6935723757/10000000000) := imul_px (-872490941/1250000000) (-6935723757/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-585641649/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-140713823/1250000000) := imul_px (-585641649/5000000000) (-140713823/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (377509059/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3064276243/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-585641649/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-140713823/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp46 rp47 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62266048684892856323/4096000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (62266048684892856323/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2754593/1048576) (2763743/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5389/2048) (4575/1048576) (by norm_num) hx3
  have hc3r : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435242847/500000000) := cos_encl2 _ (5389/2048) (isub (-8747557589/10000000000) (-435242847/500000000) (imul_py (-4363124397/5000000000) (-1745233147/2000000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-4261759/2000000000) (4261759/2000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (615247959/1250000000) := sin_encl2 _ (5389/2048) (iadd (4845790889/10000000000) (615247959/1250000000) (imul_nn (4883864037/10000000000) (1220977631/2500000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-9518287/2500000000) (9518287/2500000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-435242847/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (615247959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5050406203/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-996559891/2000000000) := imul_px (-5050406203/10000000000) (-996559891/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2773808273/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (710427357/2500000000) := imul_nn (2773808273/10000000000) (710427357/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2030333731/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-479630803/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (64100999/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (428999711/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp49 rp50 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3928550275262122403/204800000000000000) := imul_nn (19632007594986123717/1024000000000000000) (3928550275262122403/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (349123/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (671/2048) (5571/1048576) (by norm_num) hx4
  have hc4r : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371288093/2500000000) := cos_encl2 _ (671/2048) (isub (1890164823/2000000000) (2371288093/2500000000) (imul_nn (9467921429/10000000000) (4734027529/5000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-8548657/5000000000) (8548657/5000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3268366631/10000000000) := sin_encl2 _ (671/2048) (iadd (3167715179/10000000000) (3268366631/10000000000) (imul_nn (643603639/2000000000) (643612723/2000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-6287877/1250000000) (6287877/1250000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371288093/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3268366631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (116862721/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4742577317/10000000000) := imul_nn (116862721/250000000) (4742577317/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (783397957/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (817091853/5000000000) := imul_nn (783397957/5000000000) (817091853/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2644175109/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (564810821/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3169320889/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (67003651/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp52 rp53 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9121811256307792823/409600000000000000) := imul_nn (45584109993844588941/2048000000000000000) (9121811256307792823/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786935/524288) (1793481/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6993/2048) (3273/524288) (by norm_num) hx5
  have hc5r : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9612759617/10000000000) := cos_encl2 _ (6993/2048) (isub (-120582573/125000000) (-9612759617/10000000000) (imul_py (-1203722069/1250000000) (-1925917781/2000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-2103661/1250000000) (2103661/1250000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2635643389/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2755928537/10000000000) (-2635643389/10000000000) (imul_py (-2695812229/10000000000) (-2695759697/10000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-15029077/2500000000) (15029077/2500000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9612759617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2635643389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1078523739/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4245240113/10000000000) := imul_px (-1078523739/2500000000) (-4245240113/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1232489189/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1163967423/10000000000) := imul_px (-1232489189/10000000000) (-1163967423/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1669919847/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-177648251/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (19368317/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2186215127/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp55 rp56 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20310310287497783153/819200000000000000) := imul_nn (50748003446919748083/2048000000000000000) (20310310287497783153/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3108891/524288) (3116005/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6079/1024) (3557/524288) (by norm_num) hx6
  have hc6r : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9428171967/10000000000) := cos_encl2 _ (6079/1024) (isub (9381853871/10000000000) (9428171967/10000000000) (imul_nn (2351226173/2500000000) (4702560573/5000000000) pt139.1 hd6.1 (by norm_num)) (imul_nx (-23050821/10000000000) (23050821/10000000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833428719/2500000000) := sin_encl2 _ (6079/1024) (iadd (-692282003/2000000000) (-833428719/2500000000) (imul_py (-3397601543/10000000000) (-849380837/2500000000) pt139.2 hd6.1 (by norm_num)) (imul_px (-7976059/1250000000) (7976059/1250000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9428171967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-833428719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (944220799/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (60141193/156250000) := imul_nn (944220799/2500000000) (60141193/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-706557593/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-671032179/5000000000) := imul_px (-706557593/5000000000) (-671032179/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2106963349/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (303481293/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (261858257/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (844150769/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27572087379514618527/1024000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (27572087379514618527/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (932267/524288) (940117/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3657/2048) (3925/524288) (by norm_num) hx7
  have hc7r : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1029394637/5000000000) := cos_encl2 _ (3657/2048) (isub (-551283371/2500000000) (-1029394637/5000000000) (imul_py (-532997813/2500000000) (-1065965753/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-9142779/1250000000) (9142779/1250000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9786048501/10000000000) := sin_encl2 _ (3657/2048) (iadd (4876926539/5000000000) (9786048501/10000000000) (imul_nn (9769813897/10000000000) (4885043841/5000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-15960819/10000000000) (15960819/10000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1029394637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9786048501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-833462431/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-383204323/5000000000) := imul_px (-833462431/10000000000) (-383204323/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (45387339/125000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3698780063/10000000000) := imul_nn (45387339/125000000) (3698780063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (636750459/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (830720849/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2077351817/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (283933177/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp61 rp62 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117856508257838564179/4096000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (117856508257838564179/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800877/1048576) (3817683/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (465/128) (8403/1048576) (by norm_num) hx8
  have hc8r : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4389748543/5000000000) := cos_encl2 _ (465/128) (isub (-8855382001/10000000000) (-4389748543/5000000000) (imul_py (-881758111/1000000000) (-8817297977/10000000000) pt141.1 hd8.1 (by norm_num)) (imul_nx (-37800891/10000000000) (37800891/10000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4646205347/10000000000) := sin_encl2 _ (465/128) (iadd (-4787680157/10000000000) (-4646205347/10000000000) (imul_py (-1179254621/2500000000) (-235843351/500000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-70661673/10000000000) (70661673/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4389748543/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4646205347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1565425799/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-763500021/2500000000) := imul_px (-1565425799/5000000000) (-763500021/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-846350619/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1616210061/10000000000) := imul_px (-846350619/5000000000) (-1616210061/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-46433767/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-696279193/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (615500599/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2926720771/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp64 rp65 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124532097369735440147/4096000000000000000) := imul_nn (15557997925966812183/512000000000000000) (124532097369735440147/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2754507/524288) (2763317/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10777/2048) (4405/524288) (by norm_num) hx9
  have hc9r : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (66211963/125000000) := cos_encl2 _ (10777/2048) (isub (5153500611/10000000000) (66211963/125000000) (imul_nn (5225136609/10000000000) (2612660521/5000000000) pt142.1 hd9.1 (by norm_num)) (imul_nx (-35817999/5000000000) (35817999/5000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8481992693/10000000000) := sin_encl2 _ (10777/2048) (iadd (-8570098577/10000000000) (-8481992693/10000000000) (imul_py (-1705239221/2000000000) (-1705179033/2000000000) pt142.2 hd9.1 (by norm_num)) (imul_px (-5487809/1250000000) (5487809/1250000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (66211963/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8481992693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1688596441/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1765653189/10000000000) := imul_nn (1688596441/10000000000) (1765653189/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-357087611/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-694802609/2500000000) := imul_px (-357087611/1250000000) (-694802609/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-168754239/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (373094803/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-98674623/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29502067/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp67 rp68 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65251807657837050513/2048000000000000000) := imul_nn (6521611758884385453/204800000000000000) (65251807657837050513/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (224255/524288) (233473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (447/1024) (4609/524288) (by norm_num) hx10
  have hc10r : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099437449/10000000000) := cos_encl2 _ (447/1024) (isub (4512376167/5000000000) (9099437449/10000000000) (imul_nn (1812383961/2000000000) (4531134989/5000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-37167471/10000000000) (37167471/10000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (215379043/500000000) := sin_encl2 _ (447/1024) (iadd (4148085203/10000000000) (215379043/500000000) (imul_nn (2113875673/5000000000) (4227914717/10000000000) pt143.2 hd10.1 (by norm_num)) (imul_px (-79666143/10000000000) (79666143/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9099437449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (215379043/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2802996473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1438748057/5000000000) := imul_nn (2802996473/10000000000) (1438748057/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (32208829/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (681088653/5000000000) := imul_nn (32208829/250000000) (681088653/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1317121117/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3250590917/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (223413667/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1509687641/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp70 rp71 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (135905510376443829051/4096000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (135905510376443829051/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1830425/1048576) (1849831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1797/1024) (9703/1048576) (by norm_num) hx11
  have hc11r : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739435399/10000000000) := cos_encl2 _ (1797/1024) (isub (-960728421/5000000000) (-1739435399/10000000000) (imul_py (-915242653/5000000000) (-366081387/2000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-5685721/625000000) (5685721/625000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9847977183/10000000000) := sin_encl2 _ (1797/1024) (iadd (9813679479/10000000000) (9847977183/10000000000) (imul_nn (9830617879/10000000000) (9831038783/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-21173/12500000) (21173/12500000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1739435399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9847977183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-579341271/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-514725661/10000000000) := imul_px (-579341271/10000000000) (-514725661/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2904018547/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2969278043/10000000000) := imul_nn (2904018547/10000000000) (2969278043/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2054900963/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (341983157/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (759534643/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1119741421/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp73 rp74 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140837054190085088561/4096000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (140837054190085088561/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092109/1048576) (3112307/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6059/2048) (10099/1048576) (by norm_num) hx12
  have hc12r : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814854013/10000000000) := cos_encl2 _ (6059/2048) (isub (-2462595491/2500000000) (-9814854013/10000000000) (imul_py (-9832846011/10000000000) (-4916194983/5000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-17535953/10000000000) (17535953/10000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957727047/5000000000) := sin_encl2 _ (6059/2048) (iadd (1725966281/10000000000) (957727047/5000000000) (imul_nn (455166991/2500000000) (1820752411/10000000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-94701683/10000000000) (94701683/10000000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9814854013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (957727047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-56871241/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-347353651/1250000000) := imul_px (-56871241/200000000) (-347353651/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (15270749/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (552944301/10000000000) := imul_nn (15270749/312500000) (552944301/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-788661087/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2685247/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4286337183/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1006381997/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14537363473289814511/409600000000000000) := imul_nn (72647060651356545477/2048000000000000000) (14537363473289814511/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253177/1048576) (4273671/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8327/2048) (10247/1048576) (by norm_num) hx13
  have hc13r : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2972720587/5000000000) := cos_encl2 _ (8327/2048) (isub (-1525434163/2500000000) (-2972720587/5000000000) (imul_py (-6023732727/10000000000) (-6023445099/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-3120157/400000000) (3120157/400000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396144923/500000000) := sin_encl2 _ (8327/2048) (iadd (-502563191/625000000) (-396144923/500000000) (imul_py (-498884083/625000000) (-1995441047/2500000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-919777/156250000) (919777/156250000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2972720587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-396144923/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1692318167/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1616253593/10000000000) := imul_px (-1692318167/10000000000) (-1616253593/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1115088201/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-269227563/1250000000) := imul_px (-1115088201/5000000000) (-269227563/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1240489627/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-331843509/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2056160781/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2878089481/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp79 rp80 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18696731533831830863/512000000000000000) := imul_nn (934325259333329817/25600000000000000) (18696731533831830863/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1331993/262144) (1337319/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10427/2048) (2663/262144) (by norm_num) hx14
  have hc14r : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (151741951/400000000) := cos_encl2 _ (10427/2048) (isub (90114977/250000000) (151741951/400000000) (imul_nn (924744623/2500000000) (3699169363/10000000000) pt147.1 hd14.1 (by norm_num)) (imul_nx (-23594853/2500000000) (23594853/2500000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370103631/400000000) := sin_encl2 _ (10427/2048) (iadd (-9328226467/10000000000) (-370103631/400000000) (imul_py (-9290648311/10000000000) (-9290168931/10000000000) pt147.2 hd14.1 (by norm_num)) (imul_px (-9394539/2500000000) (9394539/2500000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (151741951/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-370103631/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (235927501/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (63366819/625000000) := imul_nn (235927501/2500000000) (63366819/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-1246537367/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1211197457/5000000000) := imul_px (-1246537367/5000000000) (-1211197457/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-6149077/40000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-645348441/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-436913953/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (455694567/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp82 rp83 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (599547504874689943/16000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (599547504874689943/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3164089/524288) (3174983/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12381/2048) (5447/524288) (by norm_num) hx15
  have hc15r : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217889419/1250000000) := cos_encl2 _ (12381/2048) (isub (4846824299/5000000000) (1217889419/1250000000) (imul_nn (9718119721/10000000000) (9718644229/10000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-24471123/10000000000) (24471123/10000000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563578073/2500000000) := sin_encl2 _ (12381/2048) (iadd (-2456379779/10000000000) (-563578073/2500000000) (imul_py (-588852399/2500000000) (-94211299/400000000) pt148.2 hd15.1 (by norm_num)) (imul_px (-100970183/10000000000) (100970183/10000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1217889419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-563578073/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (612622817/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2515662993/10000000000) := imul_nn (612622817/2500000000) (2515662993/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-158558723/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-569875473/10000000000) := imul_px (-158558723/2500000000) (-569875473/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (456611009/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (233789319/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-214229769/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-57090453/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39285502752608698413/1024000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (39285502752608698413/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675963/1048576) (698245/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (671/1024) (11141/1048576) (by norm_num) hx16
  have hc16r : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996779413/5000000000) := cos_encl2 _ (671/1024) (isub (1965905067/2500000000) (3996779413/5000000000) (imul_nn (7928365779/10000000000) (1585762663/2000000000) pt149.1 hd16.1 (by norm_num)) (imul_px (-64745511/10000000000) (64745511/10000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6178003431/10000000000) := sin_encl2 _ (671/1024) (iadd (6009174003/10000000000) (6178003431/10000000000) (imul_nn (3046708369/5000000000) (761720087/1250000000) pt149.2 hd16.1 (by norm_num)) (imul_px (-16848547/2000000000) (16848547/2000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3996779413/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6178003431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1923778503/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (99919533/500000000) := imul_nn (1923778503/10000000000) (99919533/500000000) hp16 hc16 (by norm_num)
  have hi16 : (367525369/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (308900319/2000000000) := imul_nn (367525369/2500000000) (308900319/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2837000521/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (967176303/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (398952631/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1430320689/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp103 rp104 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160578032701124880147/4096000000000000000) := imul_nn (20061275385919395537/512000000000000000) (160578032701124880147/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1554815/1048576) (1577601/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3059/2048) (11393/1048576) (by norm_num) hx17
  have hc17r : (662300431/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (175800773/2000000000) := cos_encl2 _ (3059/2048) (isub (662300431/10000000000) (175800773/2000000000) (imul_nn (385314701/5000000000) (385337447/5000000000) pt150.1 hd17.1 (by norm_num)) (imul_px (-108328971/10000000000) (108328971/10000000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1245162091/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (997863233/1000000000) := sin_encl2 _ (3059/2048) (iadd (1245162091/1250000000) (997863233/1000000000) (imul_nn (4984835137/5000000000) (311570587/312500000) pt150.2 hd17.1 (by norm_num)) (imul_px (-4186773/5000000000) (4186773/5000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (662300431/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (175800773/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1245162091/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (997863233/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (157114927/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (5329747/250000000) := imul_nn (157114927/10000000000) (5329747/250000000) hp17 hc17 (by norm_num)
  have hi17 : (73846227/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (605043819/2500000000) := imul_nn (73846227/312500000) (605043819/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (374264431/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1020473773/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (552406379/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (770099193/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1020473773/5000000000) (-1473666197/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (38197768243/10000000000) (53279921829/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (2670953759/10000000000) (90605699/250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (4853471807/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (6928810449/1250000000) := iadd (4853471807/1250000000) (6928810449/1250000000) (iadd (36156820697/10000000000) (3237890977/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4140738859/1000000000) (56481828157/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1925247983/10000000000) (-1359437573/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (1255385859/312500000) (10285744923/2500000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1623846471/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4558682163/2500000000) := isub (1623846471/10000000000) (4558682163/2500000000) (isub (42766826163/10000000000) (2920353807/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-5329747/500000000) (-77330003/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (32680416989/10000000000) (16744174087/5000000000) hT hi17 (by norm_num)
  have hY := iadd (32573822049/10000000000) (33411018171/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1086417499/5000000000) (2949942097/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-605043819/5000000000) (-46523123/400000000) hM hi17 (by norm_num)
  have hYI := isub (3335913073/10000000000) (832005947/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479302133471/2500000000) (-1915036489963/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (216205597/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-638639777/156250000) (-3761010229/1250000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (523255441/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-638639777/156250000) (-29564826391/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (23046423/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-92799613853/2000000000) (-452538301923/10000000000) hw hi17 (by norm_num)
  have hZI := isub (452538301923/10000000000) (464044162111/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1370119237/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (38998646949/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (440539153/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (18841498401/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1370119237/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (440539153/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (56677/4096) (4069075/16777216) (1370119237/625000000) (440539153/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_G4x_c32
end EM

#print axioms EM.RB2_G4x_c32.tile0
#print axioms EM.RB2_G4x_c32.tile1
#print axioms EM.RB2_G4x_c32.tile2
#print axioms EM.RB2_G4x_c32.tile3
#print axioms EM.RB2_G4x_c32.tile4
#print axioms EM.RB2_G4x_c32.tile5
