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
namespace RB2_G4x_c33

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

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8766487971/10000000000) ≤ Real.cos (2703/1024) ∧ Real.cos (2703/1024) ≤ (-876648797/1000000000)) ∧ ((962261683/2000000000) ≤ Real.sin (2703/1024) ∧ Real.sin (2703/1024) ≤ (37588347/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9434560169/10000000000) ≤ Real.cos (173/512) ∧ Real.cos (173/512) ≤ (943456017/1000000000)) ∧ ((662995457/2000000000) ≤ Real.sin (173/512) ∧ Real.sin (173/512) ≤ (1657488643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-239903801/250000000) ≤ Real.cos (3509/1024) ∧ Real.cos (3509/1024) ≤ (-9596152039/10000000000)) ∧ ((-1406579721/5000000000) ≤ Real.sin (3509/1024) ∧ Real.sin (3509/1024) ≤ (-2813159441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2362673073/2500000000) ≤ Real.cos (6093/1024) ∧ Real.cos (6093/1024) ≤ (9450692293/10000000000)) ∧ ((-3268702373/10000000000) ≤ Real.sin (6093/1024) ∧ Real.sin (6093/1024) ≤ (-817175593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-874043309/1000000000) ≤ Real.cos (7473/2048) ∧ Real.cos (7473/2048) ≤ (-8740433089/10000000000)) ∧ ((-971696031/2000000000) ≤ Real.sin (7473/2048) ∧ Real.sin (7473/2048) ≤ (-2429240077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((179731099/200000000) ≤ Real.cos (465/1024) ∧ Real.cos (465/1024) ≤ (8986554951/10000000000)) ∧ ((4386551051/10000000000) ≤ Real.sin (465/1024) ∧ Real.sin (465/1024) ≤ (1096637763/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-402514321/2000000000) ≤ Real.cos (227/128) ∧ Real.cos (227/128) ≤ (-503142901/2500000000)) ∧ ((9795384399/10000000000) ≤ Real.sin (227/128) ∧ Real.sin (227/128) ≤ (24488461/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1973146727/2000000000) ≤ Real.cos (3049/1024) ∧ Real.cos (3049/1024) ≤ (-4932866817/5000000000)) ∧ ((102074189/625000000) ≤ Real.sin (3049/1024) ∧ Real.sin (3049/1024) ≤ (65327481/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-366668279/625000000) ≤ Real.cos (8367/2048) ∧ Real.cos (8367/2048) ≤ (-5866692463/10000000000)) ∧ ((-8098266453/10000000000) ≤ Real.sin (8367/2048) ∧ Real.sin (8367/2048) ≤ (-2024566613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((971102527/2500000000) ≤ Real.cos (2617/512) ∧ Real.cos (2617/512) ≤ (3884410109/10000000000)) ∧ ((-4607367961/5000000000) ≤ Real.sin (2617/512) ∧ Real.sin (2617/512) ≤ (-9214735921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((390596061/400000000) ≤ Real.cos (12423/2048) ∧ Real.cos (12423/2048) ≤ (4882450763/5000000000)) ∧ ((-1077810071/5000000000) ≤ Real.sin (12423/2048) ∧ Real.sin (12423/2048) ≤ (-2155620141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2173081/39062500) ≤ Real.cos (3103/2048) ∧ Real.cos (3103/2048) ≤ (556308737/10000000000)) ∧ ((4992257019/5000000000) ≤ Real.sin (3103/2048) ∧ Real.sin (3103/2048) ≤ (9984514039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4933250449/5000000000) ≤ Real.cos (6769/2048) ∧ Real.cos (6769/2048) ≤ (-9866500897/10000000000)) ∧ ((-814272689/5000000000) ≤ Real.sin (6769/2048) ∧ Real.sin (6769/2048) ≤ (-1628545377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9468055057/10000000000) ≤ Real.cos (671/2048) ∧ Real.cos (671/2048) ≤ (4734027529/5000000000)) ∧ ((1609031807/5000000000) ≤ Real.sin (671/2048) ∧ Real.sin (671/2048) ≤ (643612723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1881024229/2000000000) ≤ Real.cos (6079/1024) ∧ Real.cos (6079/1024) ≤ (4702560573/5000000000)) ∧ ((-3397601543/10000000000) ≤ Real.sin (6079/1024) ∧ Real.sin (6079/1024) ≤ (-1698800771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-532997813/2500000000) ≤ Real.cos (3657/2048) ∧ Real.cos (3657/2048) ≤ (-2131991251/10000000000)) ∧ ((9770087681/10000000000) ≤ Real.sin (3657/2048) ∧ Real.sin (3657/2048) ≤ (4885043841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-881758111/1000000000) ≤ Real.cos (465/128) ∧ Real.cos (465/128) ≤ (-8817581109/10000000000)) ∧ ((-1179254621/2500000000) ≤ Real.sin (465/128) ∧ Real.sin (465/128) ≤ (-4717018483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5225321041/10000000000) ≤ Real.cos (10777/2048) ∧ Real.cos (10777/2048) ≤ (2612660521/5000000000)) ∧ ((-1705239221/2000000000) ≤ Real.sin (10777/2048) ∧ Real.sin (10777/2048) ≤ (-1065774513/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9062269977/10000000000) ≤ Real.cos (447/1024) ∧ Real.cos (447/1024) ≤ (4531134989/5000000000)) ∧ ((1056978679/2500000000) ≤ Real.sin (447/1024) ∧ Real.sin (447/1024) ≤ (4227914717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-915242653/5000000000) ≤ Real.cos (1797/1024) ∧ Real.cos (1797/1024) ≤ (-366097061/2000000000)) ∧ ((4915519391/5000000000) ≤ Real.sin (1797/1024) ∧ Real.sin (1797/1024) ≤ (9831038783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9832846011/10000000000) ≤ Real.cos (6059/2048) ∧ Real.cos (6059/2048) ≤ (-983284601/1000000000)) ∧ ((182075241/1000000000) ≤ Real.sin (6059/2048) ∧ Real.sin (6059/2048) ≤ (1820752411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6023732727/10000000000) ≤ Real.cos (8327/2048) ∧ Real.cos (8327/2048) ≤ (-3011866363/5000000000)) ∧ ((-498884083/625000000) ≤ Real.sin (8327/2048) ∧ Real.sin (8327/2048) ≤ (-7982145327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((1849584681/5000000000) ≤ Real.cos (10427/2048) ∧ Real.cos (10427/2048) ≤ (3699169363/10000000000)) ∧ ((-9290648311/10000000000) ≤ Real.sin (10427/2048) ∧ Real.sin (10427/2048) ≤ (-929064831/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((2429661057/2500000000) ≤ Real.cos (12381/2048) ∧ Real.cos (12381/2048) ≤ (9718644229/10000000000)) ∧ ((-588852399/2500000000) ≤ Real.sin (12381/2048) ∧ Real.sin (12381/2048) ≤ (-471081919/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((3964406657/5000000000) ≤ Real.cos (671/1024) ∧ Real.cos (671/1024) ≤ (1585762663/2000000000)) ∧ ((1218752139/2000000000) ≤ Real.sin (671/1024) ∧ Real.sin (671/1024) ≤ (761720087/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((770674893/10000000000) ≤ Real.cos (3059/2048) ∧ Real.cos (3059/2048) ≤ (385337447/5000000000)) ∧ ((9970258783/10000000000) ≤ Real.sin (3059/2048) ∧ Real.sin (3059/2048) ≤ (311570587/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-6293127041/10000000000) ≤ Real.cos (4611/2048) ∧ Real.cos (4611/2048) ≤ (-9833011/15625000)) ∧ ((3885760931/5000000000) ≤ Real.sin (4611/2048) ∧ Real.sin (4611/2048) ≤ (7771521863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-9898542121/10000000000) ≤ Real.cos (3071/1024) ∧ Real.cos (3071/1024) ≤ (-247463553/250000000)) ∧ ((1420867301/10000000000) ≤ Real.sin (3071/1024) ∧ Real.sin (3071/1024) ≤ (710433651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-1687660113/2000000000) ≤ Real.cos (3797/1024) ∧ Real.cos (3797/1024) ≤ (-2109575141/2500000000)) ∧ ((-2683052533/5000000000) ≤ Real.sin (3797/1024) ∧ Real.sin (3797/1024) ≤ (-1073221013/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 67 128 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 66 128 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56677/4096) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56677/4096) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19642751376271618239/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (19642751376271618239/2048000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1734263/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1695/512) (1417/524288) (by norm_num) hx2
  have hc2r : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4926515447/5000000000) := cos_encl2 _ (1695/512) (isub (-9862156207/10000000000) (-4926515447/5000000000) (imul_py (-9857611553/10000000000) (-2464393887/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2272327/5000000000) (2272327/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827433547/5000000000) := sin_encl2 _ (1695/512) (iadd (-1708157829/10000000000) (-827433547/5000000000) (imul_py (-1681515533/10000000000) (-168150939/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3330287/1250000000) (3330287/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4926515447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-827433547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-871699897/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6929516813/10000000000) := imul_px (-871699897/1250000000) (-6929516813/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1207850269/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1163847903/10000000000) := imul_px (-1207850269/10000000000) (-1163847903/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (378300103/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3070483187/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1207850269/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1163847903/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31133024342394823753/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (31133024342394823753/2048000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (172707/65536) (173277/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2703/1024) (285/65536) (by norm_num) hx3
  have hc3r : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4372740937/5000000000) := cos_encl2 _ (2703/1024) (isub (-2196852793/2500000000) (-4372740937/5000000000) (imul_py (-8766487971/10000000000) (-350656203/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20923201/10000000000) (20923201/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1212357931/2500000000) := sin_encl2 _ (2703/1024) (iadd (1193284903/2500000000) (1212357931/2500000000) (imul_nn (120281573/250000000) (37588347/78125000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9530827/2500000000) (9530827/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4372740937/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1212357931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2536707843/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2503026909/5000000000) := imul_px (-2536707843/5000000000) (-2503026909/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (34152769/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2799821529/10000000000) := imul_nn (34152769/125000000) (2799821529/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1023507431/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1935570631/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1524371251/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (817986813/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39285502752569591283/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (39285502752569591283/2048000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (43577/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (173/512) (711/131072) (by norm_num) hx4
  have hc4r : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9452542263/10000000000) := cos_encl2 _ (173/512) (isub (9416439269/10000000000) (9452542263/10000000000) (imul_nn (4717210681/5000000000) (943456017/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17982093/10000000000) (17982093/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683077527/5000000000) := sin_encl2 _ (173/512) (iadd (652750149/2000000000) (1683077527/5000000000) (imul_nn (3314928513/10000000000) (1657488643/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-6397221/1250000000) (6397221/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9452542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1683077527/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4657501617/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4726272259/10000000000) := imul_nn (4657501617/10000000000) (4726272259/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (807148219/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1683077929/10000000000) := imul_nn (807148219/5000000000) (1683077929/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (522097351/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (697675407/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3138667689/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (663810311/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91218112562974606059/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (91218112562974606059/4096000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1793321/524288) (1799895/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3509/1024) (3287/524288) (by norm_num) hx5
  have hc5r : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2394581617/2500000000) := cos_encl2 _ (3509/1024) (isub (-9613789017/10000000000) (-2394581617/2500000000) (imul_py (-239903801/250000000) (-1919192689/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-17636977/10000000000) (17636977/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-275294151/1000000000) := sin_encl2 _ (3509/1024) (iadd (-574664417/2000000000) (-275294151/1000000000) (imul_py (-1406579721/5000000000) (-2813104153/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60162643/10000000000) (60162643/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2394581617/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-275294151/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4299418821/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-846006711/2000000000) := imul_px (-4299418821/10000000000) (-846006711/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-3212473/25000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-303942317/2500000000) := imul_px (-3212473/25000000) (-303942317/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-844466033/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1439331927/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1853678489/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2103282287/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101551551437385536917/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (101551551437385536917/4096000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6232003/1048576) (6246461/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6093/1024) (7229/1048576) (by norm_num) hx6
  have hc6r : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9473227093/10000000000) := cos_encl2 _ (6093/1024) (isub (4713966451/5000000000) (9473227093/10000000000) (imul_nn (4725233851/5000000000) (9450692293/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-56337/25000000) (56337/25000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-640694113/2000000000) := sin_encl2 _ (6093/1024) (iadd (-3333856501/10000000000) (-640694113/2000000000) (imul_py (-3268702373/10000000000) (-3268624693/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-4072133/625000000) (4072133/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9473227093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-640694113/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (189771669/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (966857509/2500000000) := imul_nn (189771669/500000000) (966857509/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-272208333/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-257926297/2000000000) := imul_px (-272208333/2000000000) (-257926297/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1053250657/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2428098109/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61579603/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (406825401/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110288349517955038583/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (110288349517955038583/4096000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1879811/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3687/2048) (7933/1048576) (by norm_num) hx7
  have hc7r : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100568713/5000000000) := cos_encl2 _ (3687/2048) (isub (-2348545307/10000000000) (-1100568713/5000000000) (imul_py (-2274873919/10000000000) (-1137404407/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18417847/2500000000) (18417847/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1951004163/2000000000) := sin_encl2 _ (3687/2048) (iadd (9720321023/10000000000) (1951004163/2000000000) (imul_nn (4868765789/5000000000) (486890513/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3442111/2000000000) (3442111/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1100568713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1951004163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-35506681/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-819399429/10000000000) := imul_px (-35506681/400000000) (-819399429/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (113078263/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (737410539/2000000000) := imul_nn (113078263/312500000) (737410539/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1218834289/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (40217467/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (102778531/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4500703497/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (117856508257735071977/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (117856508257735071977/4096000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3817673/1048576) (3834679/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7473/2048) (8503/1048576) (by norm_num) hx8
  have hc8r : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8700747847/10000000000) := cos_encl2 _ (7473/2048) (isub (-8779830957/10000000000) (-8700747847/10000000000) (imul_py (-874043309/1000000000) (-4370072857/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39397867/10000000000) (39397867/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478744343/1000000000) := sin_encl2 _ (7473/2048) (iadd (-2464678569/5000000000) (-478744343/1000000000) (imul_py (-971696031/2000000000) (-4858320413/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-70876983/10000000000) (70876983/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8700747847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-478744343/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3104140259/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-605321339/2000000000) := imul_px (-3104140259/10000000000) (-605321339/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-348558327/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-333068113/2000000000) := imul_px (-348558327/2000000000) (-333068113/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-188530597/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-283581603/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (473669921/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (708840733/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31133024342407972817/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (31133024342407972817/1024000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5526393/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10811/2048) (8839/1048576) (by norm_num) hx9
  have hc9r : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2718636669/5000000000) := cos_encl2 _ (10811/2048) (isub (2647410659/5000000000) (2718636669/5000000000) (imul_nn (2682976001/5000000000) (2683071327/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-17782671/2500000000) (17782671/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1678548563/2000000000) := sin_encl2 _ (10811/2048) (iadd (-2120877677/2500000000) (-1678548563/2000000000) (imul_py (-4219138331/5000000000) (-8437976861/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22617023/5000000000) (22617023/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2718636669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1678548563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (433725399/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1812425311/10000000000) := imul_nn (433725399/2500000000) (1812425311/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-706959563/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2749966813/10000000000) := imul_px (-706959563/2500000000) (-2749966813/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-75202187/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (24657331/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-459488647/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (85396119/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13050361531557049547/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (13050361531557049547/409600000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (466935/1048576) (485385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (465/1024) (9225/1048576) (by norm_num) hx10
  have hc10r : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9025146273/10000000000) := cos_encl2 _ (465/1024) (isub (4473807927/5000000000) (9025146273/10000000000) (imul_nn (1123275897/1250000000) (8986554951/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19295661/5000000000) (19295661/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232805789/5000000000) := sin_encl2 _ (465/1024) (iadd (67301887/156250000) (2232805789/5000000000) (imul_nn (2193190647/5000000000) (1096637763/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-39530263/5000000000) (39530263/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9025146273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232805789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (555807733/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (285400317/1000000000) := imul_nn (555807733/2000000000) (285400317/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1337810111/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (141215103/1000000000) := imul_nn (1337810111/10000000000) (141215103/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2628634291/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1624260233/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (109790183/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1497547149/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (67952755188170083409/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (67952755188170083409/2048000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (462455/262144) (467337/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (227/128) (2441/262144) (by norm_num) hx11
  have hc11r : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240159113/1250000000) := cos_encl2 _ (227/128) (isub (-525945763/2500000000) (-240159113/1250000000) (imul_py (-402514321/2000000000) (-2012484351/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-91211447/10000000000) (91211447/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1962824963/2000000000) := sin_encl2 _ (227/128) (iadd (4888109659/5000000000) (1962824963/2000000000) (imul_nn (9794959733/10000000000) (24488461/25000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3748083/2000000000) (3748083/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-240159113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1962824963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-317157357/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-568534173/10000000000) := imul_px (-317157357/5000000000) (-568534173/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2892933509/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1479535583/5000000000) := imul_nn (2892933509/10000000000) (1479535583/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1994319577/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2679986293/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3771254973/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (891323663/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (140837054189981369651/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (140837054189981369651/4096000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3112295/1048576) (3132057/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3049/1024) (9881/1048576) (by norm_num) hx12
  have hc12r : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924952833/5000000000) := cos_encl2 _ (3049/1024) (isub (-395244943/400000000) (-4924952833/5000000000) (imul_py (-1973146727/2000000000) (-4932647803/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-769497/500000000) (769497/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (863077179/5000000000) := sin_encl2 _ (3049/1024) (iadd (1540147179/10000000000) (863077179/5000000000) (imul_nn (102069657/625000000) (65327481/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-92967333/10000000000) (92967333/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924952833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (863077179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1426218197/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2788753203/10000000000) := imul_px (-1426218197/5000000000) (-2788753203/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (10901349/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (249149071/5000000000) := imul_nn (10901349/250000000) (249149071/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-858116817/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-10876691/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4207308933/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4954916457/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145373634732794369523/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (145373634732794369523/4096000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1068415/262144) (1073537/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8367/2048) (2561/262144) (by norm_num) hx13
  have hc13r : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1446824243/2500000000) := cos_encl2 _ (8367/2048) (isub (-594580799/1000000000) (-1446824243/2500000000) (imul_py (-366668279/625000000) (-2933206249/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39557763/5000000000) (39557763/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1608113139/2000000000) := sin_encl2 _ (8367/2048) (iadd (-509723797/625000000) (-1608113139/2000000000) (imul_py (-8098266453/10000000000) (-4048939997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57314299/10000000000) (57314299/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1446824243/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1608113139/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-329814263/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-19665781/125000000) := imul_px (-329814263/2000000000) (-19665781/125000000) hp13 hc13 (by norm_num)
  have hi13 : (-141372021/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2185808053/10000000000) := imul_px (-141372021/625000000) (-2185808053/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-626797033/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-168202939/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1945356597/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (692277101/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1869673153381885183/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (1869673153381885183/51200000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5348915/1048576) (5370317/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2617/512) (10701/1048576) (by norm_num) hx14
  have hc14r : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3978448967/10000000000) := cos_encl2 _ (2617/512) (isub (1895084487/5000000000) (3978448967/10000000000) (imul_nn (485525979/1250000000) (3884410109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47019429/5000000000) (47019429/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73396917/80000000) := sin_encl2 _ (2617/512) (iadd (-2313594343/2500000000) (-73396917/80000000) (imul_py (-4607367961/5000000000) (-368570243/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-792829/200000000) (792829/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3978448967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-73396917/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (992293539/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (212657157/2000000000) := imul_nn (992293539/10000000000) (212657157/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2473337723/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-600495049/2500000000) := imul_px (-2473337723/10000000000) (-600495049/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1514894593/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-123748721/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-263990563/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (22945513/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153484161247816736467/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (153484161247816736467/4096000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6349695/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12423/2048) (10881/1048576) (by norm_num) hx15
  have hc15r : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893635123/5000000000) := cos_encl2 _ (12423/2048) (isub (9742007059/10000000000) (4893635123/5000000000) (imul_nn (9764375779/10000000000) (4882450763/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-279609/125000000) (279609/125000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054174379/10000000000) := sin_encl2 _ (12423/2048) (iadd (-564237461/2500000000) (-2054174379/10000000000) (imul_py (-1077810071/5000000000) (-2155504081/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50664851/5000000000) (50664851/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4893635123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054174379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (615678993/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (39485371/156250000) := imul_nn (615678993/2500000000) (39485371/156250000) hp15 hc15 (by norm_num)
  have hi15 : (-23309691/400000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-64910239/1250000000) := imul_px (-23309691/400000000) (-64910239/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (947821379/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1908320139/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1110723401/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-19019213/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78571005505165424017/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (78571005505165424017/2048000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (348983/524288) (360137/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1385/2048) (5577/524288) (by norm_num) hx16
  have hc16r : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (786570743/1000000000) := cos_encl2 _ (1385/2048) (isub (3866055619/5000000000) (786570743/1000000000) (imul_nn (974836089/1250000000) (1949782489/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-33288737/5000000000) (33288737/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585460251/2500000000) := sin_encl2 _ (1385/2048) (iadd (6175563789/10000000000) (1585460251/2500000000) (imul_nn (1251705069/2000000000) (782359931/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-20740389/2500000000) (20740389/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (786570743/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1585460251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (945802879/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (491606949/2500000000) := imul_nn (945802879/5000000000) (491606949/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (377701887/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (99091313/625000000) := imul_nn (377701887/2500000000) (99091313/625000000) hp16 hs16 (by norm_num)
  have hS16 : (2839427137/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (774949587/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (400084147/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (179163413/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40144508175255219463/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (40144508175255219463/1024000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (788693/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3103/2048) (5675/524288) (by norm_num) hx17
  have hc17r : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (664383149/10000000000) := cos_encl2 _ (3103/2048) (isub (224100867/5000000000) (664383149/10000000000) (imul_nn (278138073/5000000000) (556308737/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-27018603/2500000000) (27018603/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995267819/5000000000) := sin_encl2 _ (3103/2048) (iadd (9977907529/10000000000) (4995267819/5000000000) (imul_nn (1247991141/1250000000) (9984514039/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6021599/10000000000) (6021599/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (664383149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4995267819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (21265027/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (161136679/10000000000) := imul_nn (21265027/2000000000) (161136679/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2367019779/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1211531127/5000000000) := imul_nn (2367019779/10000000000) (1211531127/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (184109517/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2017942307/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1383551963/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1928184779/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-2017942307/10000000000) (-724931223/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (9572213697/2500000000) (10678076411/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (361505459/2000000000) (2739323543/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1189951243/312500000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3417490197/625000000) := iadd (1189951243/312500000) (3417490197/625000000) (iadd (36270912481/10000000000) (51940519609/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20380420107/5000000000) (55875718919/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1928184779/10000000000) (-1361933963/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (40239336243/10000000000) (20596029159/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (930715859/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3512913491/2000000000) := isub (930715859/10000000000) (3512913491/2000000000) (isub (42122774177/10000000000) (28901951849/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-4028417/500000000) (-26165951/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (32752827151/10000000000) (33546634351/10000000000) hT hi17 (by norm_num)
  have hY := iadd (32672258811/10000000000) (33494302449/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1471237713/10000000000) (111544663/500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1211531127/10000000000) (-1165017547/10000000000) hM hi17 (by norm_num)
  have hYI := isub (131812763/500000000) (3442424387/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479825899601/2500000000) (-1917130408883/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1081619263/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-1932938799/625000000) (-20383914953/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (262083081/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-1932938799/625000000) (-19859748791/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (8714427/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-232529605163/5000000000) (-226894279837/5000000000) hw hi17 (by norm_num)
  have hZI := isub (226894279837/5000000000) (232547034017/5000000000) g3 g4 (by norm_num)
  have hPR2 : (21179685507/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (19123181019/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (358489347/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4631578177/2500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21179685507/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (358489347/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (14177/1024) (4069075/16777216) (21179685507/10000000000) (358489347/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (56677/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (56677/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19642751376323194309/2048000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (19642751376323194309/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462763/1048576) (3468693/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6769/2048) (2965/1048576) (by norm_num) hx2
  have hc2r : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232732063/1250000000) := cos_encl2 _ (6769/2048) (isub (-4935552923/5000000000) (-1232732063/1250000000) (imul_py (-4933250449/5000000000) (-2466615363/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1151237/2500000000) (1151237/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160063991/1000000000) := sin_encl2 _ (6769/2048) (iadd (-828222167/5000000000) (-160063991/1000000000) (imul_py (-814272689/5000000000) (-814269433/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-6974739/2500000000) (6974739/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232732063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-160063991/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-138844633/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1724566793/2500000000) := imul_px (-138844633/200000000) (-1724566793/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-291239413/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-22392623/200000000) := imul_px (-291239413/2500000000) (-22392623/200000000) hp2 hs2 (by norm_num)
  have hS2 : (61155367/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (775433207/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-291239413/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-22392623/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62266048684892856323/4096000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (62266048684892856323/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2754593/1048576) (2763743/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5389/2048) (4575/1048576) (by norm_num) hx3
  have hc3r : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435242847/500000000) := cos_encl2 _ (5389/2048) (isub (-8747557589/10000000000) (-435242847/500000000) (imul_py (-4363124397/5000000000) (-1745233147/2000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-4261759/2000000000) (4261759/2000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (615247959/1250000000) := sin_encl2 _ (5389/2048) (iadd (4845790889/10000000000) (615247959/1250000000) (imul_nn (4883864037/10000000000) (1220977631/2500000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-9518287/2500000000) (9518287/2500000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-435242847/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (615247959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2503622299/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-617526921/1250000000) := imul_px (-2503622299/5000000000) (-617526921/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (550020541/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (281742371/1000000000) := imul_nn (550020541/2000000000) (281742371/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-243684531/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-91924127/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1585145053/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21222407/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3928550275262122403/204800000000000000) := imul_nn (19632007594986123717/1024000000000000000) (3928550275262122403/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (349123/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (671/2048) (5571/1048576) (by norm_num) hx4
  have hc4r : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371288093/2500000000) := cos_encl2 _ (671/2048) (isub (1890164823/2000000000) (2371288093/2500000000) (imul_nn (9467921429/10000000000) (4734027529/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-8548657/5000000000) (8548657/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3268366631/10000000000) := sin_encl2 _ (671/2048) (iadd (3167715179/10000000000) (3268366631/10000000000) (imul_nn (643603639/2000000000) (643612723/2000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-6287877/1250000000) (6287877/1250000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371288093/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3268366631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4624154853/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (46914909/100000000) := imul_nn (4624154853/10000000000) (46914909/100000000) hp4 hc4 (by norm_num)
  have hi4 : (193739791/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (808290247/5000000000) := imul_nn (193739791/1250000000) (808290247/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (534935721/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (71325209/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3135063381/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1657186527/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9121811256307792823/409600000000000000) := imul_nn (45584109993844588941/2048000000000000000) (9121811256307792823/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786935/524288) (1793481/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6993/2048) (3273/524288) (by norm_num) hx5
  have hc5r : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9612759617/10000000000) := cos_encl2 _ (6993/2048) (isub (-120582573/125000000) (-9612759617/10000000000) (imul_py (-1203722069/1250000000) (-1925917781/2000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-2103661/1250000000) (2103661/1250000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2635643389/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2755928537/10000000000) (-2635643389/10000000000) (imul_py (-2695812229/10000000000) (-2695759697/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-15029077/2500000000) (15029077/2500000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9612759617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2635643389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-852038069/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-167687823/400000000) := imul_px (-852038069/2000000000) (-167687823/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-608544619/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-574711789/5000000000) := imul_px (-608544619/5000000000) (-574711789/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-79275587/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-267837443/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1917974143/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (541237369/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20310310287497783153/819200000000000000) := imul_nn (50748003446919748083/2048000000000000000) (20310310287497783153/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3108891/524288) (3116005/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6079/1024) (3557/524288) (by norm_num) hx6
  have hc6r : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9428171967/10000000000) := cos_encl2 _ (6079/1024) (isub (9381853871/10000000000) (9428171967/10000000000) (imul_nn (2351226173/2500000000) (4702560573/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-23050821/10000000000) (23050821/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833428719/2500000000) := sin_encl2 _ (6079/1024) (iadd (-692282003/2000000000) (-833428719/2500000000) (imul_py (-3397601543/10000000000) (-849380837/2500000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-7976059/1250000000) (7976059/1250000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9428171967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-833428719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (372438251/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (237220777/625000000) := imul_nn (372438251/1000000000) (237220777/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-278694407/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1323408949/10000000000) := imul_px (-278694407/2000000000) (-1323408949/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (213887077/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2456345217/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (131125527/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (841540527/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27572087379514618527/1024000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (27572087379514618527/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (932267/524288) (940117/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3657/2048) (3925/524288) (by norm_num) hx7
  have hc7r : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1029394637/5000000000) := cos_encl2 _ (3657/2048) (isub (-551283371/2500000000) (-1029394637/5000000000) (imul_py (-532997813/2500000000) (-1065965753/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9142779/1250000000) (9142779/1250000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9786048501/10000000000) := sin_encl2 _ (3657/2048) (iadd (4876926539/5000000000) (9786048501/10000000000) (imul_nn (9769813897/10000000000) (4885043841/5000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-15960819/10000000000) (15960819/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1029394637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9786048501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-820887667/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-150969097/2000000000) := imul_px (-820887667/10000000000) (-150969097/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (178810237/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (910743791/2500000000) := imul_nn (178810237/500000000) (910743791/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1317983103/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (425374933/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (128147089/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4484515691/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117856508257838564179/4096000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (117856508257838564179/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800877/1048576) (3817683/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (465/128) (8403/1048576) (by norm_num) hx8
  have hc8r : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4389748543/5000000000) := cos_encl2 _ (465/128) (isub (-8855382001/10000000000) (-4389748543/5000000000) (imul_py (-881758111/1000000000) (-8817297977/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-37800891/10000000000) (37800891/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4646205347/10000000000) := sin_encl2 _ (465/128) (iadd (-4787680157/10000000000) (-4646205347/10000000000) (imul_py (-1179254621/2500000000) (-235843351/500000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-70661673/10000000000) (70661673/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4389748543/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4646205347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1540199871/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3004786971/10000000000) := imul_px (-1540199871/5000000000) (-3004786971/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-83271217/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-795082973/5000000000) := imul_px (-83271217/500000000) (-795082973/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1762416639/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1303287239/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (608820627/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (578869949/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124532097369735440147/4096000000000000000) := imul_nn (15557997925966812183/512000000000000000) (124532097369735440147/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2754507/524288) (2763317/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10777/2048) (4405/524288) (by norm_num) hx9
  have hc9r : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (66211963/125000000) := cos_encl2 _ (10777/2048) (isub (5153500611/10000000000) (66211963/125000000) (imul_nn (5225136609/10000000000) (2612660521/5000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-35817999/5000000000) (35817999/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8481992693/10000000000) := sin_encl2 _ (10777/2048) (iadd (-8570098577/10000000000) (-8481992693/10000000000) (imul_py (-1705239221/2000000000) (-1705179033/2000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-5487809/1250000000) (5487809/1250000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (66211963/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8481992693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1659857683/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1735602967/10000000000) := imul_nn (1659857683/10000000000) (1735602967/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-702020443/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2731910171/10000000000) := imul_px (-702020443/2500000000) (-2731910171/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-25639739/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (27019733/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-11649977/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (81219787/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65251807657837050513/2048000000000000000) := imul_nn (6521611758884385453/204800000000000000) (65251807657837050513/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (224255/524288) (233473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (447/1024) (4609/524288) (by norm_num) hx10
  have hc10r : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099437449/10000000000) := cos_encl2 _ (447/1024) (isub (4512376167/5000000000) (9099437449/10000000000) (imul_nn (1812383961/2000000000) (4531134989/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-37167471/10000000000) (37167471/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (215379043/500000000) := sin_encl2 _ (447/1024) (iadd (4148085203/10000000000) (215379043/500000000) (imul_nn (2113875673/5000000000) (4227914717/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-79666143/10000000000) (79666143/10000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9099437449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (215379043/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2753024507/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (353274453/1250000000) := imul_nn (2753024507/10000000000) (353274453/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (632692167/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1337892177/10000000000) := imul_nn (632692167/5000000000) (1337892177/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2650465551/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (407313919/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (89258507/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1500331751/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (135905510376443829051/4096000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (135905510376443829051/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1830425/1048576) (1849831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1797/1024) (9703/1048576) (by norm_num) hx11
  have hc11r : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739435399/10000000000) := cos_encl2 _ (1797/1024) (isub (-960728421/5000000000) (-1739435399/10000000000) (imul_py (-915242653/5000000000) (-366081387/2000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-5685721/625000000) (5685721/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9847977183/10000000000) := sin_encl2 _ (1797/1024) (iadd (9813679479/10000000000) (9847977183/10000000000) (imul_nn (9830617879/10000000000) (9831038783/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-21173/12500000) (21173/12500000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1739435399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9847977183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-71073647/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-252586417/5000000000) := imul_px (-71073647/1250000000) (-252586417/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2850122679/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (29141707/100000000) := imul_nn (2850122679/10000000000) (29141707/100000000) hp11 hs11 (by norm_num)
  have hS11 : (16655011/80000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1376669259/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3742707749/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4414502451/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140837054190085088561/4096000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (140837054190085088561/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092109/1048576) (3112307/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6059/2048) (10099/1048576) (by norm_num) hx12
  have hc12r : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814854013/10000000000) := cos_encl2 _ (6059/2048) (isub (-2462595491/2500000000) (-9814854013/10000000000) (imul_py (-9832846011/10000000000) (-4916194983/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-17535953/10000000000) (17535953/10000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957727047/5000000000) := sin_encl2 _ (6059/2048) (iadd (1725966281/10000000000) (957727047/5000000000) (imul_nn (455166991/2500000000) (1820752411/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-94701683/10000000000) (94701683/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9814854013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (957727047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2788890991/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2725403089/10000000000) := imul_px (-2788890991/10000000000) (-2725403089/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (479268853/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (542313251/10000000000) := imul_nn (479268853/10000000000) (542313251/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-88376827/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (27935429/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2110988301/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2478407851/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14537363473289814511/409600000000000000) := imul_nn (72647060651356545477/2048000000000000000) (14537363473289814511/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253177/1048576) (4273671/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8327/2048) (10247/1048576) (by norm_num) hx13
  have hc13r : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2972720587/5000000000) := cos_encl2 _ (8327/2048) (isub (-1525434163/2500000000) (-2972720587/5000000000) (imul_py (-6023732727/10000000000) (-6023445099/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-3120157/400000000) (3120157/400000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396144923/500000000) := sin_encl2 _ (8327/2048) (iadd (-502563191/625000000) (-396144923/500000000) (imul_py (-498884083/625000000) (-1995441047/2500000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-919777/156250000) (919777/156250000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2972720587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-396144923/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-331748791/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1584188243/10000000000) := imul_px (-331748791/2000000000) (-1584188243/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2185931521/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-10555451/50000000) := imul_px (-2185931521/10000000000) (-10555451/50000000) hp13 hs13 (by norm_num)
  have hS13 : (-2365758571/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-778126407/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2036045081/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1422862751/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18696731533831830863/512000000000000000) := imul_nn (934325259333329817/25600000000000000) (18696731533831830863/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1331993/262144) (1337319/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10427/2048) (2663/262144) (by norm_num) hx14
  have hc14r : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (151741951/400000000) := cos_encl2 _ (10427/2048) (isub (90114977/250000000) (151741951/400000000) (imul_nn (924744623/2500000000) (3699169363/10000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-23594853/2500000000) (23594853/2500000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370103631/400000000) := sin_encl2 _ (10427/2048) (iadd (-9328226467/10000000000) (-370103631/400000000) (imul_py (-9290648311/10000000000) (-9290168931/10000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-9394539/2500000000) (9394539/2500000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (151741951/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-370103631/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (462226139/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (496589763/5000000000) := imul_nn (462226139/5000000000) (496589763/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-152637479/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-593240637/2500000000) := imul_px (-152637479/625000000) (-593240637/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1441306293/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-70384161/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-406154583/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (236381477/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (599547504874689943/16000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (599547504874689943/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3164089/524288) (3174983/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12381/2048) (5447/524288) (by norm_num) hx15
  have hc15r : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217889419/1250000000) := cos_encl2 _ (12381/2048) (isub (4846824299/5000000000) (1217889419/1250000000) (imul_nn (9718119721/10000000000) (9718644229/10000000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-24471123/10000000000) (24471123/10000000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563578073/2500000000) := sin_encl2 _ (12381/2048) (iadd (-2456379779/10000000000) (-563578073/2500000000) (imul_py (-588852399/2500000000) (-94211299/400000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-100970183/10000000000) (100970183/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1217889419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-563578073/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2399191917/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1231499523/5000000000) := imul_nn (2399191917/10000000000) (1231499523/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-38809847/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-278972761/5000000000) := imul_px (-38809847/625000000) (-278972761/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (119735703/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (949962879/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-205422427/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-10647821/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39285502752608698413/1024000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (39285502752608698413/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675963/1048576) (698245/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (671/1024) (11141/1048576) (by norm_num) hx16
  have hc16r : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996779413/5000000000) := cos_encl2 _ (671/1024) (isub (1965905067/2500000000) (3996779413/5000000000) (imul_nn (7928365779/10000000000) (1585762663/2000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-64745511/10000000000) (64745511/10000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6178003431/10000000000) := sin_encl2 _ (671/1024) (iadd (6009174003/10000000000) (6178003431/10000000000) (imul_nn (3046708369/5000000000) (761720087/1250000000) pt90.2 hd16.1 (by norm_num)) (imul_px (-16848547/2000000000) (16848547/2000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3996779413/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6178003431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1882556077/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (78222777/400000000) := imul_nn (1882556077/10000000000) (78222777/400000000) hp16 hc16 (by norm_num)
  have hi16 : (1438600371/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1511406231/10000000000) := imul_nn (1438600371/10000000000) (1511406231/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2840441701/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3855495183/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (102872059/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1426223663/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160578032701124880147/4096000000000000000) := imul_nn (20061275385919395537/512000000000000000) (160578032701124880147/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1554815/1048576) (1577601/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3059/2048) (11393/1048576) (by norm_num) hx17
  have hc17r : (662300431/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (175800773/2000000000) := cos_encl2 _ (3059/2048) (isub (662300431/10000000000) (175800773/2000000000) (imul_nn (385314701/5000000000) (385337447/5000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-108328971/10000000000) (108328971/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1245162091/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (997863233/1000000000) := sin_encl2 _ (3059/2048) (iadd (1245162091/1250000000) (997863233/1000000000) (imul_nn (4984835137/5000000000) (311570587/312500000) pt93.2 hd17.1 (by norm_num)) (imul_px (-4186773/5000000000) (4186773/5000000000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (662300431/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (175800773/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1245162091/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (997863233/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (76837723/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (104261447/5000000000) := imul_nn (76837723/5000000000) (104261447/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (577836981/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (295899337/1250000000) := imul_nn (577836981/2500000000) (295899337/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2994117147/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4064018077/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (8508863/31250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3793418359/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1000129449/5000000000) (-1450275493/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4706963413/1250000000) (10498025993/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (1306241291/5000000000) (1772444599/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9566982747/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (5458474367/1000000000) := iadd (9566982747/2500000000) (5458474367/1000000000) (iadd (17827724203/5000000000) (6379981809/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41407412087/10000000000) (3514653817/625000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1867073099/10000000000) (-263774753/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (9823228677/2500000000) (5030288729/1250000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (124198801/500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (18808619463/10000000000) := isub (124198801/500000000) (18808619463/10000000000) (isub (10681571463/2500000000) (58101534171/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-51316181/5000000000) (-1163071/156250000) hM hr17 (by norm_num)
  have u2 := imul_nn (1278599751/400000000) (32755247507/10000000000) hT hi17 (by norm_num)
  have hY := iadd (31862361413/10000000000) (32680810963/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2125268387/10000000000) (1442682137/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-29127591/250000000) (-22391183/200000000) hM hi17 (by norm_num)
  have hYI := isub (3244827537/10000000000) (2025233957/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1917207313181/10000000000) (-1915035269259/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2160873413/10000000000) (4324111939/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7995632347/2000000000) (-2942938991/1000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (499453027/10000000000) (204720297/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-9869677177/2500000000) (-1136231537/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (16603659/5000000000) (45083817/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-45384029829/1000000000) (-221315639699/5000000000) hw hi17 (by norm_num)
  have hZI := isub (110666121679/2500000000) (113482616481/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2716750303/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (4814289863/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2628666017/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (9705677519/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2716750303/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2628666017/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (65/128) (33/64) (56677/4096) (1989999/8388608) (2716750303/1250000000) (2628666017/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56677/4096) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56677/4096) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (19642751376271618239/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (19642751376271618239/2048000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1734263/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1695/512) (1417/524288) (by norm_num) hx2
  have hc2r : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4926515447/5000000000) := cos_encl2 _ (1695/512) (isub (-9862156207/10000000000) (-4926515447/5000000000) (imul_py (-9857611553/10000000000) (-2464393887/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2272327/5000000000) (2272327/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827433547/5000000000) := sin_encl2 _ (1695/512) (iadd (-1708157829/10000000000) (-827433547/5000000000) (imul_py (-1681515533/10000000000) (-168150939/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3330287/1250000000) (3330287/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4926515447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-827433547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-277437499/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6892093749/10000000000) := imul_px (-277437499/400000000) (-6892093749/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1201327139/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-289390627/2500000000) := imul_px (-1201327139/10000000000) (-289390627/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (122562501/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3107906251/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1201327139/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-289390627/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (31133024342394823753/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (31133024342394823753/2048000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (172707/65536) (173277/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2703/1024) (285/65536) (by norm_num) hx3
  have hc3r : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4372740937/5000000000) := cos_encl2 _ (2703/1024) (isub (-2196852793/2500000000) (-4372740937/5000000000) (imul_py (-8766487971/10000000000) (-350656203/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20923201/10000000000) (20923201/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1212357931/2500000000) := sin_encl2 _ (2703/1024) (iadd (1193284903/2500000000) (1212357931/2500000000) (imul_nn (120281573/250000000) (37588347/78125000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9530827/2500000000) (9530827/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4372740937/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1212357931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5030057439/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2481635497/5000000000) := imul_px (-5030057439/10000000000) (-2481635497/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2708871361/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (86746681/312500000) := imul_nn (2708871361/10000000000) (86746681/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-982997457/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1855364743/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (753772111/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (404582821/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (39285502752569591283/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (39285502752569591283/2048000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (43577/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (173/512) (711/131072) (by norm_num) hx4
  have hc4r : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9452542263/10000000000) := cos_encl2 _ (173/512) (isub (9416439269/10000000000) (9452542263/10000000000) (imul_nn (4717210681/5000000000) (943456017/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17982093/10000000000) (17982093/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683077527/5000000000) := sin_encl2 _ (173/512) (iadd (652750149/2000000000) (1683077527/5000000000) (imul_nn (3314928513/10000000000) (1657488643/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-6397221/1250000000) (6397221/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9452542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1683077527/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4607330833/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2337680739/5000000000) := imul_nn (4607330833/10000000000) (2337680739/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (63876287/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (332989607/2000000000) := imul_nn (63876287/400000000) (332989607/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2641335919/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (563999347/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3104451397/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3283279319/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (91218112562974606059/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (91218112562974606059/4096000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1793321/524288) (1799895/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3509/1024) (3287/524288) (by norm_num) hx5
  have hc5r : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2394581617/2500000000) := cos_encl2 _ (3509/1024) (isub (-9613789017/10000000000) (-2394581617/2500000000) (imul_py (-239903801/250000000) (-1919192689/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-17636977/10000000000) (17636977/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-275294151/1000000000) := sin_encl2 _ (3509/1024) (iadd (-574664417/2000000000) (-275294151/1000000000) (imul_py (-1406579721/5000000000) (-2813104153/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60162643/10000000000) (60162643/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2394581617/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-275294151/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1061424397/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-261073689/625000000) := imul_px (-1061424397/2500000000) (-261073689/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1268933261/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-300144539/2500000000) := imul_px (-1268933261/10000000000) (-300144539/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1604361669/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1357182289/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (229439767/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2082701163/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (101551551437385536917/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (101551551437385536917/4096000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6232003/1048576) (6246461/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6093/1024) (7229/1048576) (by norm_num) hx6
  have hc6r : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9473227093/10000000000) := cos_encl2 _ (6093/1024) (isub (4713966451/5000000000) (9473227093/10000000000) (imul_nn (4725233851/5000000000) (9450692293/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-56337/25000000) (56337/25000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-640694113/2000000000) := sin_encl2 _ (6093/1024) (iadd (-3333856501/10000000000) (-640694113/2000000000) (imul_py (-3268702373/10000000000) (-3268624693/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-4072133/625000000) (4072133/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9473227093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-640694113/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3742674837/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3813670433/10000000000) := imul_nn (3742674837/10000000000) (3813670433/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1342122367/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1271704921/10000000000) := imul_px (-1342122367/10000000000) (-1271704921/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (133644573/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (153530509/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (493395769/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (405498121/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (110288349517955038583/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (110288349517955038583/4096000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1879811/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3687/2048) (7933/1048576) (by norm_num) hx7
  have hc7r : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100568713/5000000000) := cos_encl2 _ (3687/2048) (isub (-2348545307/10000000000) (-1100568713/5000000000) (imul_py (-2274873919/10000000000) (-1137404407/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18417847/2500000000) (18417847/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1951004163/2000000000) := sin_encl2 _ (3687/2048) (iadd (9720321023/10000000000) (1951004163/2000000000) (imul_nn (4868765789/5000000000) (486890513/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3442111/2000000000) (3442111/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1100568713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1951004163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-109284307/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-807036771/10000000000) := imul_px (-109284307/1250000000) (-807036771/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (111372199/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (907856183/2500000000) := imul_nn (111372199/312500000) (907856183/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (158004839/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1649451373/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4057306137/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2221210487/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (117856508257735071977/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (117856508257735071977/4096000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3817673/1048576) (3834679/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7473/2048) (8503/1048576) (by norm_num) hx8
  have hc8r : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8700747847/10000000000) := cos_encl2 _ (7473/2048) (isub (-8779830957/10000000000) (-8700747847/10000000000) (imul_py (-874043309/1000000000) (-4370072857/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39397867/10000000000) (39397867/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478744343/1000000000) := sin_encl2 _ (7473/2048) (iadd (-2464678569/5000000000) (-478744343/1000000000) (imul_py (-971696031/2000000000) (-4858320413/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-70876983/10000000000) (70876983/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8700747847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-478744343/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3054118841/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2908042/9765625) := imul_px (-3054118841/10000000000) (-2908042/9765625) hp8 hc8 (by norm_num)
  have hi8 : (-1714707559/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-819252373/5000000000) := imul_px (-1714707559/10000000000) (-819252373/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1790080129/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-265676727/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1171299289/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (700979057/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (31133024342407972817/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (31133024342407972817/1024000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5526393/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10811/2048) (8839/1048576) (by norm_num) hx9
  have hc9r : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2718636669/5000000000) := cos_encl2 _ (10811/2048) (isub (2647410659/5000000000) (2718636669/5000000000) (imul_nn (2682976001/5000000000) (2683071327/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-17782671/2500000000) (17782671/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1678548563/2000000000) := sin_encl2 _ (10811/2048) (iadd (-2120877677/2500000000) (-1678548563/2000000000) (imul_py (-4219138331/5000000000) (-8437976861/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22617023/5000000000) (22617023/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2718636669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1678548563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (341074951/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (890789529/5000000000) := imul_nn (341074951/2000000000) (890789529/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1389855179/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-540632851/2000000000) := imul_px (-1389855179/5000000000) (-540632851/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-42352687/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (453195423/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-21855589/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (100751973/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (13050361531557049547/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (13050361531557049547/409600000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (466935/1048576) (485385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (465/1024) (9225/1048576) (by norm_num) hx10
  have hc10r : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9025146273/10000000000) := cos_encl2 _ (465/1024) (isub (4473807927/5000000000) (9025146273/10000000000) (imul_nn (1123275897/1250000000) (8986554951/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19295661/5000000000) (19295661/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232805789/5000000000) := sin_encl2 _ (465/1024) (iadd (67301887/156250000) (2232805789/5000000000) (imul_nn (2193190647/5000000000) (1096637763/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-39530263/5000000000) (39530263/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9025146273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232805789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (136474691/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2803121517/10000000000) := imul_nn (136474691/500000000) (2803121517/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1313959563/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1386974961/10000000000) := imul_nn (1313959563/10000000000) (1386974961/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1322394223/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (162815847/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (876847783/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (743863467/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (67952755188170083409/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (67952755188170083409/2048000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (462455/262144) (467337/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (227/128) (2441/262144) (by norm_num) hx11
  have hc11r : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240159113/1250000000) := cos_encl2 _ (227/128) (isub (-525945763/2500000000) (-240159113/1250000000) (imul_py (-402514321/2000000000) (-2012484351/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-91211447/10000000000) (91211447/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1962824963/2000000000) := sin_encl2 _ (227/128) (iadd (4888109659/5000000000) (1962824963/2000000000) (imul_nn (9794959733/10000000000) (24488461/25000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3748083/2000000000) (3748083/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-240159113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1962824963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-311271179/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-55798271/1000000000) := imul_px (-311271179/5000000000) (-55798271/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (283924337/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1452076627/5000000000) := imul_nn (283924337/1000000000) (1452076627/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (252780761/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (269833423/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3716091153/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1097970047/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (140837054189981369651/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (140837054189981369651/4096000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3112295/1048576) (3132057/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3049/1024) (9881/1048576) (by norm_num) hx12
  have hc12r : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924952833/5000000000) := cos_encl2 _ (3049/1024) (isub (-395244943/400000000) (-4924952833/5000000000) (imul_py (-1973146727/2000000000) (-4932647803/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-769497/500000000) (769497/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (863077179/5000000000) := sin_encl2 _ (3049/1024) (iadd (1540147179/10000000000) (863077179/5000000000) (imul_nn (102069657/625000000) (65327481/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-92967333/10000000000) (92967333/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924952833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (863077179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-559518943/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2735136283/10000000000) := imul_px (-559518943/2000000000) (-2735136283/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (106917583/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (488717733/10000000000) := imul_nn (106917583/2500000000) (488717733/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-775348627/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-36802053/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (828752297/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4880597921/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (145373634732794369523/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (145373634732794369523/4096000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1068415/262144) (1073537/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8367/2048) (2561/262144) (by norm_num) hx13
  have hc13r : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1446824243/2500000000) := cos_encl2 _ (8367/2048) (isub (-594580799/1000000000) (-1446824243/2500000000) (imul_py (-366668279/625000000) (-2933206249/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39557763/5000000000) (39557763/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1608113139/2000000000) := sin_encl2 _ (8367/2048) (iadd (-509723797/625000000) (-1608113139/2000000000) (imul_py (-8098266453/10000000000) (-4048939997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57314299/10000000000) (57314299/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1446824243/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1608113139/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-404088771/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-385512511/2500000000) := imul_px (-404088771/2500000000) (-385512511/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1108538523/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1071221569/5000000000) := imul_px (-1108538523/5000000000) (-1071221569/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2391703711/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1578852097/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1926684439/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2738154783/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (1869673153381885183/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (1869673153381885183/51200000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5348915/1048576) (5370317/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2617/512) (10701/1048576) (by norm_num) hx14
  have hc14r : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3978448967/10000000000) := cos_encl2 _ (2617/512) (isub (1895084487/5000000000) (3978448967/10000000000) (imul_nn (485525979/1250000000) (3884410109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47019429/5000000000) (47019429/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73396917/80000000) := sin_encl2 _ (2617/512) (iadd (-2313594343/2500000000) (-73396917/80000000) (imul_py (-4607367961/5000000000) (-368570243/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-792829/200000000) (792829/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3978448967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-73396917/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (972044397/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (130198473/1250000000) := imul_nn (972044397/10000000000) (130198473/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-302858177/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2352964421/10000000000) := imul_px (-302858177/1250000000) (-2352964421/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-709829657/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-537264313/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-496180977/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (192595181/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (153484161247816736467/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (153484161247816736467/4096000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6349695/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12423/2048) (10881/1048576) (by norm_num) hx15
  have hc15r : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893635123/5000000000) := cos_encl2 _ (12423/2048) (isub (9742007059/10000000000) (4893635123/5000000000) (imul_nn (9764375779/10000000000) (4882450763/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-279609/125000000) (279609/125000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054174379/10000000000) := sin_encl2 _ (12423/2048) (iadd (-564237461/2500000000) (-2054174379/10000000000) (imul_py (-1077810071/5000000000) (-2155504081/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50664851/5000000000) (50664851/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4893635123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054174379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1205580353/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2474161129/10000000000) := imul_nn (1205580353/5000000000) (2474161129/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-570542903/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-254205551/5000000000) := imul_px (-570542903/10000000000) (-254205551/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (61968837/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (121056051/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-26668097/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-6161037/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (78571005505165424017/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (78571005505165424017/2048000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (348983/524288) (360137/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1385/2048) (5577/524288) (by norm_num) hx16
  have hc16r : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (786570743/1000000000) := cos_encl2 _ (1385/2048) (isub (3866055619/5000000000) (786570743/1000000000) (imul_nn (974836089/1250000000) (1949782489/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-33288737/5000000000) (33288737/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585460251/2500000000) := sin_encl2 _ (1385/2048) (iadd (6175563789/10000000000) (1585460251/2500000000) (imul_nn (1251705069/2000000000) (782359931/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-20740389/2500000000) (20740389/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (786570743/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1585460251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (74042909/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1924291457/10000000000) := imul_nn (74042909/400000000) (1924291457/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (7392171/50000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (387871993/2500000000) := imul_nn (7392171/50000000) (387871993/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2842574117/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3861188273/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (5146379/125000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (44633351/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (40144508175255219463/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (40144508175255219463/1024000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (788693/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3103/2048) (5675/524288) (by norm_num) hx17
  have hc17r : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (664383149/10000000000) := cos_encl2 _ (3103/2048) (isub (224100867/5000000000) (664383149/10000000000) (imul_nn (278138073/5000000000) (556308737/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-27018603/2500000000) (27018603/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995267819/5000000000) := sin_encl2 _ (3103/2048) (iadd (9977907529/10000000000) (4995267819/5000000000) (imul_nn (1247991141/1250000000) (9984514039/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6021599/10000000000) (6021599/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (664383149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4995267819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (103997519/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (157609201/10000000000) := imul_nn (103997519/10000000000) (157609201/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (18087517/78125000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1185009237/5000000000) := imul_nn (18087517/78125000) (1185009237/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (736642909/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2009398737/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (170432031/625000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1899142853/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-989000941/5000000000) (-356811409/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (37732719613/10000000000) (26293113503/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (1767957823/10000000000) (2679356417/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (18761337777/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (53838337787/10000000000) := iadd (18761337777/5000000000) (53838337787/10000000000) (iadd (35754717731/10000000000) (5115898137/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10193044471/2500000000) (27819576069/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-934734373/5000000000) (-16510603/125000000) hM hI17 (by norm_num)
  have f3 := icmul (307487789/78125000) (20145157029/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (901356033/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4537545973/2500000000) := isub (901356033/5000000000) (4537545973/2500000000) (isub (10523256531/2500000000) (14377155221/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-77573279/10000000000) (-25186899/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (32035818781/10000000000) (32812257721/10000000000) hT hi17 (by norm_num)
  have hY := iadd (15979122751/5000000000) (32761883923/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1439030123/10000000000) (545514073/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-291623367/2500000000) (-560713027/5000000000) hM hi17 (by norm_num)
  have hYI := isub (2560456177/10000000000) (5232109/15625000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1919302377701/10000000000) (-1917129188179/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2162055969/10000000000) (4326477051/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-30249971423/10000000000) (-19937667917/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (125139917/2500000000) (512691527/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-5949882351/2000000000) (-18912284863/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4496969/2000000000) (3409463/500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-90975641847/2000000000) (-221927083407/5000000000) hw hi17 (by norm_num)
  have hZI := isub (443876651659/10000000000) (90989279699/2000000000) g3 g4 (by norm_num)
  have hPR2 : (10497951571/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (18883253879/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (737377/3200000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (19100085209/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10497951571/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (737377/3200000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (65/128) (33/64) (14177/1024) (1989999/8388608) (10497951571/5000000000) (737377/3200000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt96.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt96.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt96.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt96.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-276642451/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6866963437/10000000000) := imul_px (-276642451/400000000) (-6866963437/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1122472429/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-208449951/2000000000) := imul_px (-1122472429/10000000000) (-208449951/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (123357549/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3133036563/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1122472429/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-208449951/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4940402467/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4851152301/10000000000) := imul_px (-4940402467/10000000000) (-4851152301/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2769421531/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2875375891/10000000000) := imul_nn (2769421531/10000000000) (2875375891/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-928231871/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-859057869/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (823474551/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (229140767/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt102.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1147585543/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4672653009/10000000000) := imul_nn (1147585543/2500000000) (4672653009/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (287311471/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1551674321/10000000000) := imul_nn (287311471/2000000000) (1551674321/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (273387843/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2954537271/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3083506457/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3384800457/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt105.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt105.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt105.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt105.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2117114907/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2077150667/5000000000) := imul_px (-2117114907/5000000000) (-2077150667/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1149537209/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1032403517/10000000000) := imul_px (-1149537209/10000000000) (-1032403517/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-187543923/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1199764063/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (60436539/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (117619847/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt108.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3634031303/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3724745759/10000000000) := imul_nn (3634031303/10000000000) (3724745759/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-295185353/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1354939661/10000000000) := imul_px (-295185353/2000000000) (-1354939661/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2133679919/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (39452839/156250000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (458042483/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (997457279/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt111.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt111.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt111.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt111.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-755803879/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-319951781/5000000000) := imul_px (-755803879/10000000000) (-319951781/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3533593077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (902205689/2500000000) := imul_nn (3533593077/10000000000) (902205689/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (34446901/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (942539067/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (99790889/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (921256007/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp115 rp116 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt114.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt114.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt114.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt114.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1539584433/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-119251141/400000000) := imul_px (-1539584433/5000000000) (-119251141/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-1591416377/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-735386811/5000000000) := imul_px (-1591416377/10000000000) (-735386811/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-850646413/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1096200391/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2400219183/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3135506413/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp118 rp119 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (48147353/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1660565077/10000000000) := imul_nn (48147353/312500000) (1660565077/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-281411799/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2712929343/10000000000) := imul_px (-281411799/1000000000) (-2712929343/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-16057753/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (282182343/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-413898807/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (42257707/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt120.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (85173467/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (352297263/1250000000) := imul_nn (85173467/312500000) (352297263/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (1147469059/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1267057049/10000000000) := imul_nn (1147469059/10000000000) (1267057049/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1282486707/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (338274279/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (183392563/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1689634119/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt123.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt123.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt123.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt123.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1014761/20000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-98648709/2500000000) := imul_px (-1014761/20000000) (-98648709/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2806512371/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1438377807/5000000000) := imul_nn (2806512371/10000000000) (1438377807/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1028796457/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1494073977/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3540082623/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4566389733/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt126.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt126.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt126.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt126.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1363151369/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1325886459/5000000000) := imul_px (-1363151369/5000000000) (-1325886459/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (519581349/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (7911021/125000000) := imul_nn (519581349/10000000000) (7911021/125000000) hp12 hs12 (by norm_num)
  have hS12 : (-10448591/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (84093759/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1014915993/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5199271413/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp130 rp131 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-8537653/50000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1593226397/10000000000) := imul_px (-8537653/50000000) (-1593226397/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2111712059/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-200519787/1000000000) := imul_px (-2111712059/10000000000) (-200519787/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-297030053/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1256851361/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1947951913/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3194073543/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp133 rp134 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt132.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt132.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt132.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt132.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (405288477/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (924659569/10000000000) := imul_nn (405288477/5000000000) (924659569/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-303497883/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2343409077/10000000000) := imul_px (-303497883/1250000000) (-2343409077/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-156566347/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-20761987/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-480031151/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (425332233/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp136 rp137 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt135.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (580643881/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (74996157/312500000) := imul_nn (580643881/2500000000) (74996157/312500000) hp15 hc15 (by norm_num)
  have hi15 : (-44122809/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-297265107/5000000000) := imul_px (-44122809/625000000) (-297265107/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (378456027/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (129230327/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-237199219/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (64033563/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp139 rp140 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt138.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt138.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt138.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt138.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1872532761/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (493258709/2500000000) := imul_nn (1872532761/10000000000) (493258709/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (132744421/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1438941247/10000000000) := imul_nn (132744421/1000000000) (1438941247/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (525888963/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1010180017/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (28289623/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1695075499/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp142 rp143 h1 h2
  have hx17r : (5009829495625741787/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (5009829495625741787/128000000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1509715/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (22701/1048576) (by norm_num) hx17
  have hc17r : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306726349/10000000000) := cos_encl2 _ (2993/2048) (isub (175214087/2000000000) (1306726349/10000000000) (imul_nn (1091270493/10000000000) (1091526291/10000000000) pt141.1 hd17.1 (by norm_num)) (imul_px (-107600029/5000000000) (107600029/5000000000) pt141.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981940431/5000000000) := sin_encl2 _ (2993/2048) (iadd (1982857939/2000000000) (4981940431/5000000000) (imul_nn (4968960271/5000000000) (1988050003/2000000000) pt141.2 hd17.1 (by norm_num)) (imul_px (-23630847/10000000000) (23630847/10000000000) pt141.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1306726349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4981940431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (1988271/100000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (30320381/1000000000) := imul_nn (1988271/100000000) (30320381/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (2250081037/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2311950499/10000000000) := imul_nn (2250081037/10000000000) (2311950499/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (565654383/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2171961939/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (37367643/156250000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2003512999/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp145 rp146 h1 h2
  have hx18r : (2555449930449114919/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4093199964945921519/102400000000000000) := imul_nn (2555449930449114919/64000000000000000) (4093199964945921519/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (292209/131072) (297999/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (2895/131072) (by norm_num) hx18
  have hc18r : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6119941661/10000000000) := cos_encl2 _ (4611/2048) (isub (-32323887/50000000) (-6119941661/10000000000) (imul_py (-6293127041/10000000000) (-314579601/500000000) pt144.1 hd18.1 (by norm_num)) (imul_px (-171650359/10000000000) (171650359/10000000000) pt144.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1977629693/2500000000) := sin_encl2 _ (4611/2048) (iadd (7630629323/10000000000) (1977629693/2500000000) (imul_nn (971203279/1250000000) (7771521863/10000000000) pt144.2 hd18.1 (by norm_num)) (imul_nx (-138996909/10000000000) (138996909/10000000000) pt144.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6119941661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1977629693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-728239109/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1348001113/10000000000) := imul_px (-728239109/5000000000) (-1348001113/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1680750797/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1782195669/10000000000) := imul_nn (1680750797/10000000000) (1782195669/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1371793697/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (599184553/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4072279949/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5789221667/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp148 rp149 h1 h2
  have hx19r : (20826016899637574427/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10424418150869557191/256000000000000000) := imul_nn (20826016899637574427/512000000000000000) (10424418150869557191/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1560647/524288) (1584057/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (11705/524288) (by norm_num) hx19
  have hc19r : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972870733/2000000000) := cos_encl2 _ (3071/1024) (isub (-9930263717/10000000000) (-1972870733/2000000000) (imul_py (-9898542121/10000000000) (-9896075261/10000000000) pt147.1 hd19.1 (by norm_num)) (imul_px (-7930399/2500000000) (7930399/2500000000) pt147.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (20523217/125000000) := sin_encl2 _ (3071/1024) (iadd (599761571/5000000000) (20523217/125000000) (imul_nn (3551283/25000000) (710433651/5000000000) pt147.2 hd19.1 (by norm_num)) (imul_nx (-110495029/5000000000) (110495029/5000000000) pt147.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1972870733/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (20523217/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-87028949/400000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-264016303/1250000000) := imul_px (-87028949/400000000) (-264016303/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (256838857/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (71946287/2000000000) := imul_nn (256838857/10000000000) (71946287/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-200982507/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (883792341/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2164559403/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (3074476551/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp151 rp152 h1 h2
  have hx20r : (21188814370840715577/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (84848125183895064501/2048000000000000000) := imul_nn (21188814370840715577/512000000000000000) (84848125183895064501/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3864303/1048576) (3911953/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (3797/1024) (23825/1048576) (by norm_num) hx20
  have hc20r : (-4280112699/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2078549391/2500000000) := cos_encl2 _ (3797/1024) (isub (-4280112699/5000000000) (-2078549391/2500000000) (imul_py (-1687660113/2000000000) (-8436122397/10000000000) pt150.1 hd20.1 (by norm_num)) (imul_nx (-121924833/10000000000) (121924833/10000000000) pt150.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-2778917073/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129324771/250000000) := sin_encl2 _ (3797/1024) (iadd (-2778917073/5000000000) (-129324771/250000000) (imul_py (-2683052533/5000000000) (-67058999/125000000) pt150.2 hd20.1 (by norm_num)) (imul_nx (-4793227/250000000) (4793227/250000000) pt150.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4280112699/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2078549391/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-2778917073/5000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-129324771/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1826593473/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-866527003/5000000000) := imul_px (-1826593473/10000000000) (-866527003/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-9265147/78125000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1078284757/10000000000) := imul_px (-9265147/78125000) (-1078284757/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2630523501/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-169852333/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (314317999/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1014133669/2000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (202363131/5000000000) (1274159821/10000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (8684262527/2000000000) (35062631723/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-1826593473/500000000) (-866527003/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (7294169437/10000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (36738343147/10000000000) := iadd (7294169437/10000000000) (36738343147/10000000000) (iadd (43826038897/10000000000) (71399423267/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18189530547/5000000000) (-5866042731/5000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-122805249/500000000) (-1497921713/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-9265147/3906250) (-1078284757/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-13315444241/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (7221397919/5000000000) := isub (-13315444241/10000000000) (7221397919/5000000000) (isub (-34881139381/10000000000) (-4637990241/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (825908549/10000000000) (442378107/5000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-8200523703/5000000000) (-1489591423/1000000000) hT hi20 (by norm_num)
  have hY := iadd (-15575138857/10000000000) (-27365543/19531250) u1 u2 (by norm_num)
  have v1 := imul_px (-25261038543/10000000000) (-1496324583/625000000) hT hr20 (by norm_num)
  have v2 := imul_nx (513870079/10000000000) (287219557/5000000000) hM hi20 (by norm_num)
  have hYI := isub (-25835477657/10000000000) (-24455063407/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-383022190571/2000000000) (-955424213409/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4317016601/10000000000) (81032753/125000000) hT h2s (by norm_num)
  have g1 := imul_nx (66232070419/2000000000) (21863307291/625000000) hw hr20 (by norm_num)
  have g2 := imul_px (-384399549/5000000000) (-465497319/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (330391552997/10000000000) (349347419337/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-592055591/5000000000) (-748162291/10000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (206043873157/10000000000) (113560220797/5000000000) hw hi20 (by norm_num)
  have hZI := isub (-28538069097/1250000000) (-25849004431/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3135275983/2000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (5747690853/1250000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-509795377/2500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (13249450593/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3135275983/2000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 20 σ t (33/64) (67/128) (28323/2048) (3579947/16777216) (3135275983/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp153 rp154 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt96.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt96.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt96.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt96.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3439355113/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-106716843/156250000) := imul_px (-3439355113/5000000000) (-106716843/156250000) hp2 hc2 (by norm_num)
  have hi2 : (-1116410377/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1036621017/10000000000) := imul_px (-1116410377/10000000000) (-1036621017/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1560644887/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (49533157/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1116410377/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1036621017/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp155 rp156 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1224545259/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2404846689/5000000000) := imul_px (-1224545259/2500000000) (-2404846689/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1372876749/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2850802491/10000000000) := imul_nn (1372876749/5000000000) (2850802491/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-888445631/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-163957133/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1629343121/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (907090737/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp157 rp158 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt102.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4540895153/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4622319099/10000000000) := imul_nn (4540895153/10000000000) (4622319099/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (284216561/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (306991931/2000000000) := imul_nn (284216561/2000000000) (306991931/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2764003891/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2982747769/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1525212963/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3349141129/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp159 rp160 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt105.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt105.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt105.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt105.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2090661507/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4102393021/10000000000) := imul_px (-2090661507/5000000000) (-4102393021/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-567586857/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-254875889/2500000000) := imul_px (-567586857/5000000000) (-254875889/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1417319123/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-279911313/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (478813053/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2329637573/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp161 rp162 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt108.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3583516347/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1836484631/5000000000) := imul_nn (3583516347/10000000000) (1836484631/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-72770519/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-334026321/2500000000) := imul_px (-72770519/500000000) (-334026321/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (270774653/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (255332401/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (57480229/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (993532289/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt111.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt111.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt111.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt111.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-744400643/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-12604981/200000000) := imul_px (-744400643/10000000000) (-12604981/200000000) hp7 hc7 (by norm_num)
  have hi7 : (217517511/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3554374427/10000000000) := imul_nn (217517511/625000000) (3554374427/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1421796581/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (24038437/125000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (492515251/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1136976679/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp165 rp166 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt114.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt114.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt114.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt114.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-121181999/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2933237009/10000000000) := imul_px (-121181999/400000000) (-2933237009/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-391442923/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1447072987/10000000000) := imul_px (-391442923/2500000000) (-1447072987/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-803876697/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1010162049/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (593587579/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3100833729/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp167 rp168 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1514493221/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1632303323/10000000000) := imul_nn (1514493221/10000000000) (1632303323/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1383111753/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2666756869/10000000000) := imul_px (-1383111753/5000000000) (-2666756869/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-93260173/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (311070637/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-39187319/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (21703843/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp169 rp170 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt120.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (669239799/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (346016481/1250000000) := imul_nn (669239799/2500000000) (346016481/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (563505859/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1244467861/10000000000) := imul_nn (563505859/5000000000) (1244467861/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2583699023/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1695136561/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (22973079/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1678544721/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp171 rp172 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt123.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt123.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt123.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt123.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-497963897/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-387271499/10000000000) := imul_px (-497963897/10000000000) (-387271499/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (344303243/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2823365177/10000000000) := imul_nn (344303243/1250000000) (2823365177/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1042867563/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3003001623/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (436195559/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2250954949/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp173 rp174 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt126.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt126.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt126.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt126.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1336943329/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1300394831/5000000000) := imul_px (-1336943329/5000000000) (-1300394831/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (20383673/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (124142771/2000000000) := imul_nn (20383673/400000000) (124142771/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-147037883/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (402211961/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3999156297/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5122623753/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp175 rp176 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt129.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-209206843/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1561618019/10000000000) := imul_px (-209206843/1250000000) (-1561618019/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2069817611/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-245677037/1250000000) := imul_px (-2069817611/10000000000) (-245677037/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-565451569/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-579703029/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (964669343/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3157207457/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp177 rp178 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt132.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt132.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt132.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt132.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (794035827/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (452895191/5000000000) := imul_nn (794035827/10000000000) (452895191/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2378436109/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-573897011/2500000000) := imul_px (-2378436109/10000000000) (-573897011/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1467770449/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-63403919/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-449097423/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (861619413/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp179 rp180 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt135.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt135.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt135.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt135.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2273953743/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2349636919/10000000000) := imul_nn (2273953743/10000000000) (2349636919/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-172796489/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-582084067/10000000000) := imul_px (-172796489/2500000000) (-582084067/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (403091647/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2096021243/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1140283379/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (139767673/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp181 rp182 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt138.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt138.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt138.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt138.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (916204033/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (482689183/2500000000) := imul_nn (916204033/5000000000) (482689183/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1298999691/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1408107677/10000000000) := imul_nn (1298999691/10000000000) (1408107677/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (4122799/15625000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (161071119/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (19839539/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1687643023/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp183 rp184 h1 h2
  have hx17r : (5009829495625741787/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (5009829495625741787/128000000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1509715/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (22701/1048576) (by norm_num) hx17
  have hc17r : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306726349/10000000000) := cos_encl2 _ (2993/2048) (isub (175214087/2000000000) (1306726349/10000000000) (imul_nn (1091270493/10000000000) (1091526291/10000000000) pt141.1 hd17.1 (by norm_num)) (imul_px (-107600029/5000000000) (107600029/5000000000) pt141.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981940431/5000000000) := sin_encl2 _ (2993/2048) (iadd (1982857939/2000000000) (4981940431/5000000000) (imul_nn (4968960271/5000000000) (1988050003/2000000000) pt141.2 hd17.1 (by norm_num)) (imul_px (-23630847/10000000000) (23630847/10000000000) pt141.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1306726349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4981940431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (48618633/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (296566283/10000000000) := imul_nn (48618633/2500000000) (296566283/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (440164803/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (282667361/1250000000) := imul_nn (440164803/2000000000) (282667361/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (708266473/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2161672129/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2359540327/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3948981911/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp185 rp186 h1 h2
  have hx18r : (2555449930449114919/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4093199964945921519/102400000000000000) := imul_nn (2555449930449114919/64000000000000000) (4093199964945921519/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (292209/131072) (297999/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (2895/131072) (by norm_num) hx18
  have hc18r : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6119941661/10000000000) := cos_encl2 _ (4611/2048) (isub (-32323887/50000000) (-6119941661/10000000000) (imul_py (-6293127041/10000000000) (-314579601/500000000) pt144.1 hd18.1 (by norm_num)) (imul_px (-171650359/10000000000) (171650359/10000000000) pt144.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1977629693/2500000000) := sin_encl2 _ (4611/2048) (iadd (7630629323/10000000000) (1977629693/2500000000) (imul_nn (971203279/1250000000) (7771521863/10000000000) pt144.2 hd18.1 (by norm_num)) (imul_nx (-138996909/10000000000) (138996909/10000000000) pt144.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6119941661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1977629693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1423957843/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-658951501/5000000000) := imul_px (-1423957843/10000000000) (-658951501/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (328644613/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (871201323/5000000000) := imul_nn (328644613/2000000000) (871201323/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1409108049/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (375680157/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (31271589/78125000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5691384557/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp187 rp188 h1 h2
  have hx19r : (20826016899637574427/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10424418150869557191/256000000000000000) := imul_nn (20826016899637574427/512000000000000000) (10424418150869557191/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1560647/524288) (1584057/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (11705/524288) (by norm_num) hx19
  have hc19r : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972870733/2000000000) := cos_encl2 _ (3071/1024) (isub (-9930263717/10000000000) (-1972870733/2000000000) (imul_py (-9898542121/10000000000) (-9896075261/10000000000) pt147.1 hd19.1 (by norm_num)) (imul_px (-7930399/2500000000) (7930399/2500000000) pt147.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (20523217/125000000) := sin_encl2 _ (3071/1024) (iadd (599761571/5000000000) (20523217/125000000) (imul_nn (3551283/25000000) (710433651/5000000000) pt147.2 hd19.1 (by norm_num)) (imul_nx (-110495029/5000000000) (110495029/5000000000) pt147.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1972870733/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (20523217/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1063122939/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-206409869/1000000000) := imul_px (-1063122939/5000000000) (-206409869/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (7843691/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (35155083/1000000000) := imul_nn (7843691/312500000) (35155083/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-717137829/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (470671283/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (132930047/312500000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6042935387/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-448608567/10000000000) (341760997/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (58763388901/10000000000) (16714263571/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-20199335841/5000000000) (-3921787511/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (4479027163/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (22347601871/5000000000) := iadd (4479027163/2500000000) (22347601871/5000000000) (iadd (29157390167/5000000000) (20978269713/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9917722037/10000000000) (13018381591/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-719959099/2500000000) (-398790141/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (149030129/312500000) (667946577/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-7301618551/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (11129253859/10000000000) := isub (-7301618551/5000000000) (11129253859/10000000000) (isub (-1980942833/2500000000) (15898217987/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (48377313/500000000) (253322263/2500000000) hM hr19 (by norm_num)
  have u2 := imul_nn (866850413/2500000000) (4861803789/10000000000) hT hi19 (by norm_num)
  have hY := iadd (554368489/1250000000) (5875092841/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-73512771/25000000) (-14257197299/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-167535943/10000000000) (-23531073/2000000000) hM hi19 (by norm_num)
  have hYI := isub (-5857490607/2000000000) (-5669371731/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957553645373/5000000000) (-1910844764709/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237762451/5000000000) (8643493653/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (197208608781/5000000000) (25449931143/625000000) hw hr19 (by norm_num)
  have g2 := imul_nn (40633613/2500000000) (303862737/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (197289876007/5000000000) (16300110441/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-459454819/2500000000) (-668306123/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-67325755761/10000000000) (-23980921413/5000000000) hw hi19 (by norm_num)
  have hZI := isub (922480471/200000000) (13197828703/2000000000) g3 g4 (by norm_num)
  have hPR2 : (8354587589/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (22132511299/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-227509427/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (13031203223/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8354587589/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (67/128) (17/32) (28323/2048) (898075/4194304) (8354587589/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (56677/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (56677/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19642751376323194309/2048000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (19642751376323194309/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462763/1048576) (3468693/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6769/2048) (2965/1048576) (by norm_num) hx2
  have hc2r : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232732063/1250000000) := cos_encl2 _ (6769/2048) (isub (-4935552923/5000000000) (-1232732063/1250000000) (imul_py (-4933250449/5000000000) (-2466615363/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1151237/2500000000) (1151237/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160063991/1000000000) := sin_encl2 _ (6769/2048) (iadd (-828222167/5000000000) (-160063991/1000000000) (imul_py (-814272689/5000000000) (-814269433/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-6974739/2500000000) (6974739/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232732063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-160063991/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1380947987/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6861012207/10000000000) := imul_px (-1380947987/2000000000) (-6861012207/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-231733253/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-27839611/250000000) := imul_px (-231733253/2000000000) (-27839611/250000000) hp2 hs2 (by norm_num)
  have hS2 : (619052013/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3138987793/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-231733253/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-27839611/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62266048684892856323/4096000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (62266048684892856323/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2754593/1048576) (2763743/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5389/2048) (4575/1048576) (by norm_num) hx3
  have hc3r : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435242847/500000000) := cos_encl2 _ (5389/2048) (isub (-8747557589/10000000000) (-435242847/500000000) (imul_py (-4363124397/5000000000) (-1745233147/2000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-4261759/2000000000) (4261759/2000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (615247959/1250000000) := sin_encl2 _ (5389/2048) (iadd (4845790889/10000000000) (615247959/1250000000) (imul_nn (4883864037/10000000000) (1220977631/2500000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-9518287/2500000000) (9518287/2500000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-435242847/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (615247959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-248222581/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4897995513/10000000000) := imul_px (-248222581/500000000) (-4897995513/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (340824987/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2793345407/10000000000) := imul_nn (340824987/1250000000) (2793345407/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-373838311/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-43975193/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1567933631/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1679760967/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3928550275262122403/204800000000000000) := imul_nn (19632007594986123717/1024000000000000000) (3928550275262122403/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (349123/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (671/2048) (5571/1048576) (by norm_num) hx4
  have hc4r : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371288093/2500000000) := cos_encl2 _ (671/2048) (isub (1890164823/2000000000) (2371288093/2500000000) (imul_nn (9467921429/10000000000) (4734027529/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-8548657/5000000000) (8548657/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3268366631/10000000000) := sin_encl2 _ (671/2048) (iadd (3167715179/10000000000) (3268366631/10000000000) (imul_nn (643603639/2000000000) (643612723/2000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-6287877/1250000000) (6287877/1250000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371288093/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3268366631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (571792917/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1160238503/2500000000) := imul_nn (571792917/1250000000) (1160238503/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (191652821/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (799583319/5000000000) := imul_nn (191652821/1250000000) (799583319/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2705151781/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (720486573/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3101156199/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (655785521/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9121811256307792823/409600000000000000) := imul_nn (45584109993844588941/2048000000000000000) (9121811256307792823/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786935/524288) (1793481/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6993/2048) (3273/524288) (by norm_num) hx5
  have hc5r : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9612759617/10000000000) := cos_encl2 _ (6993/2048) (isub (-120582573/125000000) (-9612759617/10000000000) (imul_py (-1203722069/1250000000) (-1925917781/2000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-2103661/1250000000) (2103661/1250000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2635643389/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2755928537/10000000000) (-2635643389/10000000000) (imul_py (-2695812229/10000000000) (-2695759697/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-15029077/2500000000) (15029077/2500000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9612759617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2635643389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4206959039/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4139813957/10000000000) := imul_px (-4206959039/10000000000) (-4139813957/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1201881643/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1135061493/10000000000) := imul_px (-1201881643/10000000000) (-1135061493/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-750903629/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-251573533/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (474818639/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (8374477/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20310310287497783153/819200000000000000) := imul_nn (50748003446919748083/2048000000000000000) (20310310287497783153/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3108891/524288) (3116005/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6079/1024) (3557/524288) (by norm_num) hx6
  have hc6r : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9428171967/10000000000) := cos_encl2 _ (6079/1024) (isub (9381853871/10000000000) (9428171967/10000000000) (imul_nn (2351226173/2500000000) (4702560573/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-23050821/10000000000) (23050821/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833428719/2500000000) := sin_encl2 _ (6079/1024) (iadd (-692282003/2000000000) (-833428719/2500000000) (imul_py (-3397601543/10000000000) (-849380837/2500000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-7976059/1250000000) (7976059/1250000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9428171967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-833428719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3672611023/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3742772551/10000000000) := imul_nn (3672611023/10000000000) (3742772551/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-687051023/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-326253163/2500000000) := imul_px (-687051023/5000000000) (-326253163/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (434160753/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1242452443/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (52517251/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (41942673/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27572087379514618527/1024000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (27572087379514618527/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (932267/524288) (940117/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3657/2048) (3925/524288) (by norm_num) hx7
  have hc7r : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1029394637/5000000000) := cos_encl2 _ (3657/2048) (isub (-551283371/2500000000) (-1029394637/5000000000) (imul_py (-532997813/2500000000) (-1065965753/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9142779/1250000000) (9142779/1250000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9786048501/10000000000) := sin_encl2 _ (3657/2048) (iadd (4876926539/5000000000) (9786048501/10000000000) (imul_nn (9769813897/10000000000) (4885043841/5000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-15960819/10000000000) (15960819/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1029394637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9786048501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-161700513/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-743456699/10000000000) := imul_px (-161700513/2000000000) (-743456699/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1761124247/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3588011959/10000000000) := imul_nn (1761124247/5000000000) (3588011959/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (3405753/25000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1741448187/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1011855251/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4426865419/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp115 rp116 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117856508257838564179/4096000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (117856508257838564179/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800877/1048576) (3817683/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (465/128) (8403/1048576) (by norm_num) hx8
  have hc8r : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4389748543/5000000000) := cos_encl2 _ (465/128) (isub (-8855382001/10000000000) (-4389748543/5000000000) (imul_py (-881758111/1000000000) (-8817297977/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-37800891/10000000000) (37800891/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4646205347/10000000000) := sin_encl2 _ (465/128) (iadd (-4787680157/10000000000) (-4646205347/10000000000) (imul_py (-1179254621/2500000000) (-235843351/500000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-70661673/10000000000) (70661673/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4389748543/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4646205347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3030761259/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-46193229/156250000) := imul_px (-3030761259/10000000000) (-46193229/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-819293597/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1564541389/10000000000) := imul_px (-819293597/5000000000) (-1564541389/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1668460059/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1214918469/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (240883381/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (286232403/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp118 rp119 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124532097369735440147/4096000000000000000) := imul_nn (15557997925966812183/512000000000000000) (124532097369735440147/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2754507/524288) (2763317/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10777/2048) (4405/524288) (by norm_num) hx9
  have hc9r : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (66211963/125000000) := cos_encl2 _ (10777/2048) (isub (5153500611/10000000000) (66211963/125000000) (imul_nn (5225136609/10000000000) (2612660521/5000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-35817999/5000000000) (35817999/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8481992693/10000000000) := sin_encl2 _ (10777/2048) (iadd (-8570098577/10000000000) (-8481992693/10000000000) (imul_py (-1705239221/2000000000) (-1705179033/2000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-5487809/1250000000) (5487809/1250000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (66211963/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8481992693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1631607943/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (213258027/1250000000) := imul_nn (1631607943/10000000000) (213258027/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2760290181/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-167838423/625000000) := imul_px (-2760290181/10000000000) (-167838423/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-9213029/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (491145747/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-351456371/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (88454631/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65251807657837050513/2048000000000000000) := imul_nn (6521611758884385453/204800000000000000) (65251807657837050513/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (224255/524288) (233473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (447/1024) (4609/524288) (by norm_num) hx10
  have hc10r : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099437449/10000000000) := cos_encl2 _ (447/1024) (isub (4512376167/5000000000) (9099437449/10000000000) (imul_nn (1812383961/2000000000) (4531134989/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-37167471/10000000000) (37167471/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (215379043/500000000) := sin_encl2 _ (447/1024) (iadd (4148085203/10000000000) (215379043/500000000) (imul_nn (2113875673/5000000000) (4227914717/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-79666143/10000000000) (79666143/10000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9099437449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (215379043/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (675985833/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2775810111/10000000000) := imul_nn (675985833/2500000000) (2775810111/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (248564989/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1314040189/10000000000) := imul_nn (248564989/2000000000) (1314040189/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (166693201/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1633477929/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (445684287/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1490949451/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (135905510376443829051/4096000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (135905510376443829051/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1830425/1048576) (1849831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1797/1024) (9703/1048576) (by norm_num) hx11
  have hc11r : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739435399/10000000000) := cos_encl2 _ (1797/1024) (isub (-960728421/5000000000) (-1739435399/10000000000) (imul_py (-915242653/5000000000) (-366081387/2000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-5685721/625000000) (5685721/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9847977183/10000000000) := sin_encl2 _ (1797/1024) (iadd (9813679479/10000000000) (9847977183/10000000000) (imul_nn (9830617879/10000000000) (9831038783/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-21173/12500000) (21173/12500000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1739435399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9847977183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-17438647/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-247898597/5000000000) := imul_px (-17438647/312500000) (-247898597/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (111889059/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2860086473/10000000000) := imul_nn (111889059/400000000) (2860086473/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (131815907/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (346394833/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3688595049/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1087758981/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140837054190085088561/4096000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (140837054190085088561/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092109/1048576) (3112307/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6059/2048) (10099/1048576) (by norm_num) hx12
  have hc12r : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814854013/10000000000) := cos_encl2 _ (6059/2048) (isub (-2462595491/2500000000) (-9814854013/10000000000) (imul_py (-9832846011/10000000000) (-4916194983/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-17535953/10000000000) (17535953/10000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957727047/5000000000) := sin_encl2 _ (6059/2048) (iadd (1725966281/10000000000) (957727047/5000000000) (imul_nn (455166991/2500000000) (1820752411/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-94701683/10000000000) (94701683/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9814854013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (957727047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2735271479/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2673004249/10000000000) := imul_px (-2735271479/10000000000) (-2673004249/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (117513597/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (13297167/250000000) := imul_nn (117513597/2500000000) (13297167/250000000) hp12 hs12 (by norm_num)
  have hS12 : (-626216967/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (19630883/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4158649437/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1220730651/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp130 rp131 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14537363473289814511/409600000000000000) := imul_nn (72647060651356545477/2048000000000000000) (14537363473289814511/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253177/1048576) (4273671/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8327/2048) (10247/1048576) (by norm_num) hx13
  have hc13r : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2972720587/5000000000) := cos_encl2 _ (8327/2048) (isub (-1525434163/2500000000) (-2972720587/5000000000) (imul_py (-6023732727/10000000000) (-6023445099/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-3120157/400000000) (3120157/400000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396144923/500000000) := sin_encl2 _ (8327/2048) (iadd (-502563191/625000000) (-396144923/500000000) (imul_py (-498884083/625000000) (-1995441047/2500000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-919777/156250000) (919777/156250000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2972720587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-396144923/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-812917831/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1552759353/10000000000) := imul_px (-812917831/5000000000) (-1552759353/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-535641051/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2069208041/10000000000) := imul_px (-535641051/2500000000) (-2069208041/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2252052629/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-727302469/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2016085233/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2813714563/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp133 rp134 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18696731533831830863/512000000000000000) := imul_nn (934325259333329817/25600000000000000) (18696731533831830863/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1331993/262144) (1337319/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10427/2048) (2663/262144) (by norm_num) hx14
  have hc14r : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (151741951/400000000) := cos_encl2 _ (10427/2048) (isub (90114977/250000000) (151741951/400000000) (imul_nn (924744623/2500000000) (3699169363/10000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-23594853/2500000000) (23594853/2500000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370103631/400000000) := sin_encl2 _ (10427/2048) (iadd (-9328226467/10000000000) (-370103631/400000000) (imul_py (-9290648311/10000000000) (-9290168931/10000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-9394539/2500000000) (9394539/2500000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (151741951/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-370103631/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (905587299/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (121614041/1250000000) := imul_nn (905587299/10000000000) (121614041/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2392363211/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-29056729/125000000) := imul_px (-2392363211/10000000000) (-29056729/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-134646533/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-48169261/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-188138989/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (489176243/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp136 rp137 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (599547504874689943/16000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (599547504874689943/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3164089/524288) (3174983/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12381/2048) (5447/524288) (by norm_num) hx15
  have hc15r : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217889419/1250000000) := cos_encl2 _ (12381/2048) (isub (4846824299/5000000000) (1217889419/1250000000) (imul_nn (9718119721/10000000000) (9718644229/10000000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-24471123/10000000000) (24471123/10000000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563578073/2500000000) := sin_encl2 _ (12381/2048) (iadd (-2456379779/10000000000) (-563578073/2500000000) (imul_py (-588852399/2500000000) (-94211299/400000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-100970183/10000000000) (100970183/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1217889419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-563578073/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1174483047/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (482287583/2000000000) := imul_nn (1174483047/5000000000) (482287583/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-75994781/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-21850609/400000000) := imul_px (-75994781/1250000000) (-21850609/400000000) hp15 hs15 (by norm_num)
  have hS15 : (250625191/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (385949061/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-492118113/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-28544491/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp139 rp140 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39285502752608698413/1024000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (39285502752608698413/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675963/1048576) (698245/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (671/1024) (11141/1048576) (by norm_num) hx16
  have hc16r : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996779413/5000000000) := cos_encl2 _ (671/1024) (isub (1965905067/2500000000) (3996779413/5000000000) (imul_nn (7928365779/10000000000) (1585762663/2000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-64745511/10000000000) (64745511/10000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6178003431/10000000000) := sin_encl2 _ (671/1024) (iadd (6009174003/10000000000) (6178003431/10000000000) (imul_nn (3046708369/5000000000) (761720087/1250000000) pt90.2 hd16.1 (by norm_num)) (imul_px (-16848547/2000000000) (16848547/2000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3996779413/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6178003431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (921108349/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (23920823/125000000) := imul_nn (921108349/5000000000) (23920823/125000000) hp16 hc16 (by norm_num)
  have hi16 : (1407774067/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (739510047/5000000000) := imul_nn (1407774067/10000000000) (739510047/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1422358731/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (768682229/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (423537841/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (177741389/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-930826137/5000000000) (-271137133/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (45760583/78125000) (19675485751/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (921108349/312500000) (23920823/7812500) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (16735584759/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (24469226763/5000000000) := iadd (16735584759/5000000000) (24469226763/5000000000) (iadd (79914047/200000000) (9159900043/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (983531893/250000000) (26590944027/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-688747883/10000000000) (-50460563/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (1407774067/625000000) (739510047/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3969699117/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (6269250173/2000000000) := isub (3969699117/2500000000) (6269250173/2000000000) (isub (9885779493/2500000000) (53870635937/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-231732973/2500000000) (-175586279/2000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (19468937939/10000000000) (20465435027/10000000000) hT hi16 (by norm_num)
  have hY := iadd (18542006047/10000000000) (1224218977/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3184637667/1250000000) (1654981061/625000000) hT hr16 (by norm_num)
  have v2 := imul_py (-716400359/10000000000) (-83861541/1250000000) hM hi16 (by norm_num)
  have hYI := isub (408562401/156250000) (5439219467/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-76688194871/400000000) (-1915032827853/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2160873413/5000000000) (1621541977/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-18344447357/500000000) (-88197636317/2500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (60840431/1000000000) (959317267/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-36628054283/1000000000) (-351831228001/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (99519927/1250000000) (310308949/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-283558452967/10000000000) (-1078373421/40000000) hw hi16 (by norm_num)
  have hZI := isub (135194757333/5000000000) (284799688763/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21769706541/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (37834996191/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1844513261/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (9877792873/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21769706541/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1844513261/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (33/64) (67/128) (56677/4096) (2008241/8388608) (21769706541/10000000000) (1844513261/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c33
end EM

#print axioms EM.RB2_G4x_c33.tile0
#print axioms EM.RB2_G4x_c33.tile1
#print axioms EM.RB2_G4x_c33.tile2
#print axioms EM.RB2_G4x_c33.tile3
#print axioms EM.RB2_G4x_c33.tile4
#print axioms EM.RB2_G4x_c33.tile5
