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
namespace RB2_G4x_c34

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

theorem pt0 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8766487971/10000000000) ≤ Real.cos (2703/1024) ∧ Real.cos (2703/1024) ≤ (-876648797/1000000000)) ∧ ((962261683/2000000000) ≤ Real.sin (2703/1024) ∧ Real.sin (2703/1024) ≤ (37588347/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9434560169/10000000000) ≤ Real.cos (173/512) ∧ Real.cos (173/512) ≤ (943456017/1000000000)) ∧ ((662995457/2000000000) ≤ Real.sin (173/512) ∧ Real.sin (173/512) ≤ (1657488643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-239903801/250000000) ≤ Real.cos (3509/1024) ∧ Real.cos (3509/1024) ≤ (-9596152039/10000000000)) ∧ ((-1406579721/5000000000) ≤ Real.sin (3509/1024) ∧ Real.sin (3509/1024) ≤ (-2813159441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2362673073/2500000000) ≤ Real.cos (6093/1024) ∧ Real.cos (6093/1024) ≤ (9450692293/10000000000)) ∧ ((-3268702373/10000000000) ≤ Real.sin (6093/1024) ∧ Real.sin (6093/1024) ≤ (-817175593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-874043309/1000000000) ≤ Real.cos (7473/2048) ∧ Real.cos (7473/2048) ≤ (-8740433089/10000000000)) ∧ ((-971696031/2000000000) ≤ Real.sin (7473/2048) ∧ Real.sin (7473/2048) ≤ (-2429240077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((179731099/200000000) ≤ Real.cos (465/1024) ∧ Real.cos (465/1024) ≤ (8986554951/10000000000)) ∧ ((4386551051/10000000000) ≤ Real.sin (465/1024) ∧ Real.sin (465/1024) ≤ (1096637763/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-402514321/2000000000) ≤ Real.cos (227/128) ∧ Real.cos (227/128) ≤ (-503142901/2500000000)) ∧ ((9795384399/10000000000) ≤ Real.sin (227/128) ∧ Real.sin (227/128) ≤ (24488461/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1973146727/2000000000) ≤ Real.cos (3049/1024) ∧ Real.cos (3049/1024) ≤ (-4932866817/5000000000)) ∧ ((102074189/625000000) ≤ Real.sin (3049/1024) ∧ Real.sin (3049/1024) ≤ (65327481/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-366668279/625000000) ≤ Real.cos (8367/2048) ∧ Real.cos (8367/2048) ≤ (-5866692463/10000000000)) ∧ ((-8098266453/10000000000) ≤ Real.sin (8367/2048) ∧ Real.sin (8367/2048) ≤ (-2024566613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((971102527/2500000000) ≤ Real.cos (2617/512) ∧ Real.cos (2617/512) ≤ (3884410109/10000000000)) ∧ ((-4607367961/5000000000) ≤ Real.sin (2617/512) ∧ Real.sin (2617/512) ≤ (-9214735921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((390596061/400000000) ≤ Real.cos (12423/2048) ∧ Real.cos (12423/2048) ≤ (4882450763/5000000000)) ∧ ((-1077810071/5000000000) ≤ Real.sin (12423/2048) ∧ Real.sin (12423/2048) ≤ (-2155620141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((2173081/39062500) ≤ Real.cos (3103/2048) ∧ Real.cos (3103/2048) ≤ (556308737/10000000000)) ∧ ((4992257019/5000000000) ≤ Real.sin (3103/2048) ∧ Real.sin (3103/2048) ≤ (9984514039/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4933250449/5000000000) ≤ Real.cos (6769/2048) ∧ Real.cos (6769/2048) ≤ (-9866500897/10000000000)) ∧ ((-814272689/5000000000) ≤ Real.sin (6769/2048) ∧ Real.sin (6769/2048) ≤ (-1628545377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9468055057/10000000000) ≤ Real.cos (671/2048) ∧ Real.cos (671/2048) ≤ (4734027529/5000000000)) ∧ ((1609031807/5000000000) ≤ Real.sin (671/2048) ∧ Real.sin (671/2048) ≤ (643612723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1881024229/2000000000) ≤ Real.cos (6079/1024) ∧ Real.cos (6079/1024) ≤ (4702560573/5000000000)) ∧ ((-3397601543/10000000000) ≤ Real.sin (6079/1024) ∧ Real.sin (6079/1024) ≤ (-1698800771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-532997813/2500000000) ≤ Real.cos (3657/2048) ∧ Real.cos (3657/2048) ≤ (-2131991251/10000000000)) ∧ ((9770087681/10000000000) ≤ Real.sin (3657/2048) ∧ Real.sin (3657/2048) ≤ (4885043841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-881758111/1000000000) ≤ Real.cos (465/128) ∧ Real.cos (465/128) ≤ (-8817581109/10000000000)) ∧ ((-1179254621/2500000000) ≤ Real.sin (465/128) ∧ Real.sin (465/128) ≤ (-4717018483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((5225321041/10000000000) ≤ Real.cos (10777/2048) ∧ Real.cos (10777/2048) ≤ (2612660521/5000000000)) ∧ ((-1705239221/2000000000) ≤ Real.sin (10777/2048) ∧ Real.sin (10777/2048) ≤ (-1065774513/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9062269977/10000000000) ≤ Real.cos (447/1024) ∧ Real.cos (447/1024) ≤ (4531134989/5000000000)) ∧ ((1056978679/2500000000) ≤ Real.sin (447/1024) ∧ Real.sin (447/1024) ≤ (4227914717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-915242653/5000000000) ≤ Real.cos (1797/1024) ∧ Real.cos (1797/1024) ≤ (-366097061/2000000000)) ∧ ((4915519391/5000000000) ≤ Real.sin (1797/1024) ∧ Real.sin (1797/1024) ≤ (9831038783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9832846011/10000000000) ≤ Real.cos (6059/2048) ∧ Real.cos (6059/2048) ≤ (-983284601/1000000000)) ∧ ((182075241/1000000000) ≤ Real.sin (6059/2048) ∧ Real.sin (6059/2048) ≤ (1820752411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6023732727/10000000000) ≤ Real.cos (8327/2048) ∧ Real.cos (8327/2048) ≤ (-3011866363/5000000000)) ∧ ((-498884083/625000000) ≤ Real.sin (8327/2048) ∧ Real.sin (8327/2048) ≤ (-7982145327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((1849584681/5000000000) ≤ Real.cos (10427/2048) ∧ Real.cos (10427/2048) ≤ (3699169363/10000000000)) ∧ ((-9290648311/10000000000) ≤ Real.sin (10427/2048) ∧ Real.sin (10427/2048) ≤ (-929064831/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((2429661057/2500000000) ≤ Real.cos (12381/2048) ∧ Real.cos (12381/2048) ≤ (9718644229/10000000000)) ∧ ((-588852399/2500000000) ≤ Real.sin (12381/2048) ∧ Real.sin (12381/2048) ≤ (-471081919/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((3964406657/5000000000) ≤ Real.cos (671/1024) ∧ Real.cos (671/1024) ≤ (1585762663/2000000000)) ∧ ((1218752139/2000000000) ≤ Real.sin (671/1024) ∧ Real.sin (671/1024) ≤ (761720087/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((-4403061557/5000000000) ≤ Real.cos (5423/2048) ∧ Real.cos (5423/2048) ≤ (-8806123113/10000000000)) ∧ ((1184593699/2500000000) ≤ Real.sin (5423/2048) ∧ Real.sin (5423/2048) ≤ (4738374797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((9398406403/10000000000) ≤ Real.cos (357/1024) ∧ Real.cos (357/1024) ≤ (2349601601/2500000000)) ∧ ((3416131887/10000000000) ≤ Real.sin (357/1024) ∧ Real.sin (357/1024) ≤ (213508243/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((-9561097607/10000000000) ≤ Real.cos (7043/2048) ∧ Real.cos (7043/2048) ≤ (-4780548803/5000000000)) ∧ ((-1465043733/5000000000) ≤ Real.sin (7043/2048) ∧ Real.sin (7043/2048) ≤ (-586017493/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((9494496941/10000000000) ≤ Real.cos (6107/1024) ∧ Real.cos (6107/1024) ≤ (4747248471/5000000000)) ∧ ((-1569596113/5000000000) ≤ Real.sin (6107/1024) ∧ Real.sin (6107/1024) ≤ (-125567689/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((-8663455501/10000000000) ≤ Real.cos (7505/2048) ∧ Real.cos (7505/2048) ≤ (-17326911/20000000)) ∧ ((-4994450801/10000000000) ≤ Real.sin (7505/2048) ∧ Real.sin (7505/2048) ≤ (-12486127/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-1094600467/5000000000) ≤ Real.cos (3669/2048) ∧ Real.cos (3669/2048) ≤ (-2189200933/10000000000)) ∧ ((4878713951/5000000000) ≤ Real.sin (3669/2048) ∧ Real.sin (3669/2048) ≤ (9757427903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp123 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt125 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp126 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt128 : ((-2853707153/5000000000) ≤ Real.cos (8407/2048) ∧ Real.cos (8407/2048) ≤ (-1141482861/2000000000)) ∧ ((-8211298433/10000000000) ≤ Real.sin (8407/2048) ∧ Real.sin (8407/2048) ≤ (-64150769/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp129 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt131 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp132 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt134 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp135 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt137 : ((1533201717/2000000000) ≤ Real.cos (357/512) ∧ Real.cos (357/512) ≤ (3833004293/5000000000)) ∧ ((6421239161/10000000000) ≤ Real.sin (357/512) ∧ Real.sin (357/512) ≤ (3210619581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp138 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt140 : ((341685809/10000000000) ≤ Real.cos (3147/2048) ∧ Real.cos (3147/2048) ≤ (34168581/1000000000)) ∧ ((1998832167/2000000000) ≤ Real.sin (3147/2048) ∧ Real.sin (3147/2048) ≤ (2498540209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp141 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt143 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp144 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt146 : ((-9838979993/10000000000) ≤ Real.cos (3401/1024) ∧ Real.cos (3401/1024) ≤ (-1229872499/1250000000)) ∧ ((-1787308791/10000000000) ≤ Real.sin (3401/1024) ∧ Real.sin (3401/1024) ≤ (-178730879/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-8845151493/10000000000) ≤ Real.cos (85/32) ∧ Real.cos (85/32) ≤ (-2211287873/2500000000)) ∧ ((4665114691/10000000000) ≤ Real.sin (85/32) ∧ Real.sin (85/32) ≤ (1166278673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((9362884239/10000000000) ≤ Real.cos (735/2048) ∧ Real.cos (735/2048) ≤ (117036053/125000000)) ∧ ((878080247/2500000000) ≤ Real.sin (735/2048) ∧ Real.sin (735/2048) ≤ (3512320989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-4762309239/5000000000) ≤ Real.cos (1767/512) ∧ Real.cos (1767/512) ≤ (-9524618477/10000000000)) ∧ ((-3046578879/10000000000) ≤ Real.sin (1767/512) ∧ Real.sin (1767/512) ≤ (-1523289439/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((9535056483/10000000000) ≤ Real.cos (12241/2048) ∧ Real.cos (12241/2048) ≤ (2383764121/2500000000)) ∧ ((-3013751459/10000000000) ≤ Real.sin (12241/2048) ∧ Real.sin (12241/2048) ≤ (-1506875729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-2563864227/10000000000) ≤ Real.cos (937/512) ∧ Real.cos (937/512) ≤ (-1281932113/5000000000)) ∧ ((1933148729/2000000000) ≤ Real.sin (937/512) ∧ Real.sin (937/512) ≤ (4832871823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-8584362853/10000000000) ≤ Real.cos (7537/2048) ∧ Real.cos (7537/2048) ≤ (-2146090713/2500000000)) ∧ ((-5129202123/10000000000) ≤ Real.sin (7537/2048) ∧ Real.sin (7537/2048) ≤ (-2564601061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((5643310657/10000000000) ≤ Real.cos (10879/2048) ∧ Real.cos (10879/2048) ≤ (2821655329/5000000000)) ∧ ((-4127742871/5000000000) ≤ Real.sin (10879/2048) ∧ Real.sin (10879/2048) ≤ (-8255485741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((8829112809/10000000000) ≤ Real.cos (1001/2048) ∧ Real.cos (1001/2048) ≤ (882911281/1000000000)) ∧ ((4695398491/10000000000) ≤ Real.sin (1001/2048) ∧ Real.sin (1001/2048) ≤ (1173849623/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-2365115739/10000000000) ≤ Real.cos (1853/1024) ∧ Real.cos (1853/1024) ≤ (-1182557869/5000000000)) ∧ ((1943257343/2000000000) ≤ Real.sin (1853/1024) ∧ Real.sin (1853/1024) ≤ (2429071679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-396806039/400000000) ≤ Real.cos (6175/2048) ∧ Real.cos (6175/2048) ≤ (-4960075487/5000000000)) ∧ ((630595879/5000000000) ≤ Real.sin (6175/2048) ∧ Real.sin (6175/2048) ≤ (1261191759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((2122863689/5000000000) ≤ Real.cos (10549/2048) ∧ Real.cos (10549/2048) ≤ (4245727379/10000000000)) ∧ ((-2263484579/2500000000) ≤ Real.sin (10549/2048) ∧ Real.sin (10549/2048) ≤ (-1810787663/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((492253917/500000000) ≤ Real.cos (12507/2048) ∧ Real.cos (12507/2048) ≤ (9845078341/10000000000)) ∧ ((-438351491/2500000000) ≤ Real.sin (12507/2048) ∧ Real.sin (12507/2048) ≤ (-1753405963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((7529507887/10000000000) ≤ Real.cos (1471/2048) ∧ Real.cos (1471/2048) ≤ (470594243/625000000)) ∧ ((3290384133/5000000000) ≤ Real.sin (1471/2048) ∧ Real.sin (1471/2048) ≤ (6580768267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((126905173/10000000000) ≤ Real.cos (3191/2048) ∧ Real.cos (3191/2048) ≤ (63452587/5000000000)) ∧ ((9999194721/10000000000) ≤ Real.sin (3191/2048) ∧ Real.sin (3191/2048) ≤ (4999597361/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-7027825533/10000000000) ≤ Real.cos (4813/2048) ∧ Real.cos (4813/2048) ≤ (-1756956383/2500000000)) ∧ ((28456189/40000000) ≤ Real.sin (4813/2048) ∧ Real.sin (4813/2048) ≤ (7114047251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((-9990982189/10000000000) ≤ Real.cos (6347/2048) ∧ Real.cos (6347/2048) ≤ (-2497745547/2500000000)) ∧ ((424587923/10000000000) ≤ Real.sin (6347/2048) ∧ Real.sin (6347/2048) ≤ (106146981/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56677/4096) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56677/4096) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19642751376271618239/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (19642751376271618239/2048000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1734263/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1695/512) (1417/524288) (by norm_num) hx2
  have hc2r : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4926515447/5000000000) := cos_encl2 _ (1695/512) (isub (-9862156207/10000000000) (-4926515447/5000000000) (imul_py (-9857611553/10000000000) (-2464393887/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2272327/5000000000) (2272327/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827433547/5000000000) := sin_encl2 _ (1695/512) (iadd (-1708157829/10000000000) (-827433547/5000000000) (imul_py (-1681515533/10000000000) (-168150939/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3330287/1250000000) (3330287/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4926515447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-827433547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-862309969/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1713718031/2500000000) := imul_px (-862309969/1250000000) (-1713718031/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1194839339/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-230262189/2000000000) := imul_px (-1194839339/10000000000) (-230262189/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (387690031/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (786281969/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1194839339/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-230262189/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31133024342394823753/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (31133024342394823753/2048000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (172707/65536) (173277/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2703/1024) (285/65536) (by norm_num) hx3
  have hc3r : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4372740937/5000000000) := cos_encl2 _ (2703/1024) (isub (-2196852793/2500000000) (-4372740937/5000000000) (imul_py (-8766487971/10000000000) (-350656203/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20923201/10000000000) (20923201/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1212357931/2500000000) := sin_encl2 _ (2703/1024) (iadd (1193284903/2500000000) (1212357931/2500000000) (imul_nn (120281573/250000000) (37588347/78125000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9530827/2500000000) (9530827/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4372740937/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1212357931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4987069497/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2460427051/5000000000) := imul_px (-4987069497/10000000000) (-2460427051/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1342860461/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2752170413/10000000000) := imul_nn (1342860461/5000000000) (2752170413/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1885549249/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-887863113/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1490881583/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (400214867/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39285502752569591283/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (39285502752569591283/2048000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (43577/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (173/512) (711/131072) (by norm_num) hx4
  have hc4r : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9452542263/10000000000) := cos_encl2 _ (173/512) (isub (9416439269/10000000000) (9452542263/10000000000) (imul_nn (4717210681/5000000000) (943456017/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17982093/10000000000) (17982093/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683077527/5000000000) := sin_encl2 _ (173/512) (iadd (652750149/2000000000) (1683077527/5000000000) (imul_nn (3314928513/10000000000) (1657488643/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-6397221/1250000000) (6397221/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9452542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1683077527/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (911540109/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (72265599/156250000) := imul_nn (911540109/2000000000) (72265599/156250000) hp4 hc4 (by norm_num)
  have hi4 : (6318821/40000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1647013163/10000000000) := imul_nn (6318821/40000000) (1647013163/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (10438091/39062500) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (284927211/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3070586833/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3247872631/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91218112562974606059/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (91218112562974606059/4096000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1793321/524288) (1799895/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3509/1024) (3287/524288) (by norm_num) hx5
  have hc5r : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2394581617/2500000000) := cos_encl2 _ (3509/1024) (isub (-9613789017/10000000000) (-2394581617/2500000000) (imul_py (-239903801/250000000) (-1919192689/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-17636977/10000000000) (17636977/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-275294151/1000000000) := sin_encl2 _ (3509/1024) (iadd (-574664417/2000000000) (-275294151/1000000000) (imul_py (-1406579721/5000000000) (-2813104153/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60162643/10000000000) (60162643/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2394581617/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-275294151/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-419264737/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4124985039/10000000000) := imul_px (-419264737/1000000000) (-4124985039/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-78317367/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1185576893/10000000000) := imul_px (-78317367/625000000) (-1185576893/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-760248037/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1275712929/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1817508961/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1031147869/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101551551437385536917/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (101551551437385536917/4096000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6232003/1048576) (6246461/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6093/1024) (7229/1048576) (by norm_num) hx6
  have hc6r : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9473227093/10000000000) := cos_encl2 _ (6093/1024) (isub (4713966451/5000000000) (9473227093/10000000000) (imul_nn (4725233851/5000000000) (9450692293/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-56337/25000000) (56337/25000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-640694113/2000000000) := sin_encl2 _ (6093/1024) (iadd (-3333856501/10000000000) (-640694113/2000000000) (imul_py (-3268702373/10000000000) (-3268624693/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-4072133/625000000) (4072133/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9473227093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-640694113/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1845324537/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (470082303/1250000000) := imul_nn (1845324537/5000000000) (470082303/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-661733083/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-627013673/5000000000) := imul_px (-661733083/5000000000) (-627013673/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2170153/10000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (496989099/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (98808559/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (101033549/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110288349517955038583/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (110288349517955038583/4096000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1879811/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3687/2048) (7933/1048576) (by norm_num) hx7
  have hc7r : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100568713/5000000000) := cos_encl2 _ (3687/2048) (isub (-2348545307/10000000000) (-1100568713/5000000000) (imul_py (-2274873919/10000000000) (-1137404407/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18417847/2500000000) (18417847/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1951004163/2000000000) := sin_encl2 _ (3687/2048) (iadd (9720321023/10000000000) (1951004163/2000000000) (imul_nn (4868765789/5000000000) (486890513/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3442111/2000000000) (3442111/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1100568713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1951004163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-215270971/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-397430273/5000000000) := imul_px (-215270971/2500000000) (-397430273/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (702027923/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1788317897/5000000000) := imul_nn (702027923/2000000000) (1788317897/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (327267279/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1690084949/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (400418241/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2192452093/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (117856508257735071977/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (117856508257735071977/4096000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3817673/1048576) (3834679/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7473/2048) (8503/1048576) (by norm_num) hx8
  have hc8r : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8700747847/10000000000) := cos_encl2 _ (7473/2048) (isub (-8779830957/10000000000) (-8700747847/10000000000) (imul_py (-874043309/1000000000) (-4370072857/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39397867/10000000000) (39397867/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478744343/1000000000) := sin_encl2 _ (7473/2048) (iadd (-2464678569/5000000000) (-478744343/1000000000) (imul_py (-971696031/2000000000) (-4858320413/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-70876983/10000000000) (70876983/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8700747847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-478744343/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3004903857/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2929849007/10000000000) := imul_px (-3004903857/10000000000) (-2929849007/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1687076249/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-806050619/5000000000) := imul_px (-1687076249/10000000000) (-806050619/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1695834741/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-619882029/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2317106161/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (693200737/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31133024342407972817/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (31133024342407972817/1024000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5526393/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10811/2048) (8839/1048576) (by norm_num) hx9
  have hc9r : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2718636669/5000000000) := cos_encl2 _ (10811/2048) (isub (2647410659/5000000000) (2718636669/5000000000) (imul_nn (2682976001/5000000000) (2683071327/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-17782671/2500000000) (17782671/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1678548563/2000000000) := sin_encl2 _ (10811/2048) (iadd (-2120877677/2500000000) (-1678548563/2000000000) (imul_py (-4219138331/5000000000) (-8437976861/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22617023/5000000000) (22617023/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2718636669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1678548563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1676350343/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (875628913/5000000000) := imul_nn (1676350343/10000000000) (875628913/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-683100407/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-265715809/1000000000) := imul_px (-683100407/2500000000) (-265715809/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-9742199/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (63936721/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-415295467/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (57822429/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13050361531557049547/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (13050361531557049547/409600000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (466935/1048576) (485385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (465/1024) (9225/1048576) (by norm_num) hx10
  have hc10r : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9025146273/10000000000) := cos_encl2 _ (465/1024) (isub (4473807927/5000000000) (9025146273/10000000000) (imul_nn (1123275897/1250000000) (8986554951/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19295661/5000000000) (19295661/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232805789/5000000000) := sin_encl2 _ (465/1024) (iadd (67301887/156250000) (2232805789/5000000000) (imul_nn (2193190647/5000000000) (1096637763/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-39530263/5000000000) (39530263/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9025146273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232805789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (335104019/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (275314737/1000000000) := imul_nn (335104019/1250000000) (275314737/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (129053417/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (340561981/2500000000) := imul_nn (129053417/1000000000) (340561981/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1330673877/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1632320569/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (875238703/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (738946391/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (67952755188170083409/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (67952755188170083409/2048000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (462455/262144) (467337/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (227/128) (2441/262144) (by norm_num) hx11
  have hc11r : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240159113/1250000000) := cos_encl2 _ (227/128) (isub (-525945763/2500000000) (-240159113/1250000000) (imul_py (-402514321/2000000000) (-2012484351/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-91211447/10000000000) (91211447/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1962824963/2000000000) := sin_encl2 _ (227/128) (iadd (4888109659/5000000000) (1962824963/2000000000) (imul_nn (9794959733/10000000000) (24488461/25000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3748083/2000000000) (3748083/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-240159113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1962824963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-122197713/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-547626957/10000000000) := imul_px (-122197713/2000000000) (-547626957/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1393274539/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2850254941/10000000000) := imul_nn (1393274539/5000000000) (2850254941/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2050359189/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2717014181/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3661787781/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4328147723/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (140837054189981369651/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (140837054189981369651/4096000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3112295/1048576) (3132057/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3049/1024) (9881/1048576) (by norm_num) hx12
  have hc12r : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924952833/5000000000) := cos_encl2 _ (3049/1024) (isub (-395244943/400000000) (-4924952833/5000000000) (imul_py (-1973146727/2000000000) (-4932647803/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-769497/500000000) (769497/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (863077179/5000000000) := sin_encl2 _ (3049/1024) (iadd (1540147179/10000000000) (863077179/5000000000) (imul_nn (102069657/625000000) (65327481/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-92967333/10000000000) (92967333/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924952833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (863077179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-342975983/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-335318789/1250000000) := imul_px (-342975983/1250000000) (-335318789/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (83889581/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (239660797/5000000000) := imul_nn (83889581/2000000000) (239660797/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-27737947/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (34463869/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2040617843/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4807469317/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145373634732794369523/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (145373634732794369523/4096000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1068415/262144) (1073537/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8367/2048) (2561/262144) (by norm_num) hx13
  have hc13r : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1446824243/2500000000) := cos_encl2 _ (8367/2048) (isub (-594580799/1000000000) (-1446824243/2500000000) (imul_py (-366668279/625000000) (-2933206249/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39557763/5000000000) (39557763/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1608113139/2000000000) := sin_encl2 _ (8367/2048) (iadd (-509723797/625000000) (-1608113139/2000000000) (imul_py (-8098266453/10000000000) (-4048939997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57314299/10000000000) (57314299/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1446824243/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1608113139/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-396071939/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-755728569/5000000000) := imul_px (-396071939/2500000000) (-755728569/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-135818239/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-419987793/2000000000) := imul_px (-135818239/625000000) (-419987793/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2277736431/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1476993269/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (954071931/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (169220647/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1869673153381885183/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (1869673153381885183/51200000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5348915/1048576) (5370317/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2617/512) (10701/1048576) (by norm_num) hx14
  have hc14r : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3978448967/10000000000) := cos_encl2 _ (2617/512) (isub (1895084487/5000000000) (3978448967/10000000000) (imul_nn (485525979/1250000000) (3884410109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47019429/5000000000) (47019429/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73396917/80000000) := sin_encl2 _ (2617/512) (iadd (-2313594343/2500000000) (-73396917/80000000) (imul_py (-4607367961/5000000000) (-368570243/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-792829/200000000) (792829/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3978448967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-73396917/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (952208223/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (255083187/2500000000) := imul_nn (952208223/10000000000) (255083187/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1186711753/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-36014817/156250000) := imul_px (-1186711753/5000000000) (-36014817/156250000) hp14 hs14 (by norm_num)
  have hS14 : (-82845513/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-456660521/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-116319911/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (25161379/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153484161247816736467/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (153484161247816736467/4096000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6349695/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12423/2048) (10881/1048576) (by norm_num) hx15
  have hc15r : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893635123/5000000000) := cos_encl2 _ (12423/2048) (isub (9742007059/10000000000) (4893635123/5000000000) (imul_nn (9764375779/10000000000) (4882450763/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-279609/125000000) (279609/125000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054174379/10000000000) := sin_encl2 _ (12423/2048) (iadd (-564237461/2500000000) (-2054174379/10000000000) (imul_py (-1077810071/5000000000) (-2155504081/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50664851/5000000000) (50664851/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4893635123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054174379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1180342161/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2422366327/10000000000) := imul_nn (1180342161/5000000000) (2422366327/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-558598993/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-248883891/5000000000) := imul_px (-558598993/10000000000) (-248883891/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (517578057/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (982852903/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1023878637/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-47592859/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78571005505165424017/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (78571005505165424017/2048000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (348983/524288) (360137/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1385/2048) (5577/524288) (by norm_num) hx16
  have hc16r : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (786570743/1000000000) := cos_encl2 _ (1385/2048) (isub (3866055619/5000000000) (786570743/1000000000) (imul_nn (974836089/1250000000) (1949782489/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-33288737/5000000000) (33288737/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585460251/2500000000) := sin_encl2 _ (1385/2048) (iadd (6175563789/10000000000) (1585460251/2500000000) (imul_nn (1251705069/2000000000) (782359931/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-20740389/2500000000) (20740389/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (786570743/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1585460251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1811407971/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (188305809/1000000000) := imul_nn (1811407971/10000000000) (188305809/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (1446754337/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (151824297/1000000000) := imul_nn (1446754337/10000000000) (151824297/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (569312817/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (481095487/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4228757/100000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (355764313/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40144508175255219463/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (40144508175255219463/1024000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (788693/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3103/2048) (5675/524288) (by norm_num) hx17
  have hc17r : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (664383149/10000000000) := cos_encl2 _ (3103/2048) (isub (224100867/5000000000) (664383149/10000000000) (imul_nn (278138073/5000000000) (556308737/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-27018603/2500000000) (27018603/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995267819/5000000000) := sin_encl2 _ (3103/2048) (iadd (9977907529/10000000000) (4995267819/5000000000) (imul_nn (1247991141/1250000000) (9984514039/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6021599/10000000000) (6021599/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (664383149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4995267819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (50860437/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (19269863/1250000000) := imul_nn (50860437/5000000000) (19269863/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (566129829/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (231813529/1000000000) := imul_nn (566129829/2500000000) (231813529/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (2948284959/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (10007307/25000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (335924377/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1870596271/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-484728933/2500000000) (-28100841/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (3718590999/1000000000) (25897893881/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (864627429/5000000000) (327587671/1250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9244062279/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (1325286177/250000000) := iadd (9244062279/2500000000) (1325286177/250000000) (iadd (17623497129/5000000000) (3149421607/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8159177081/2000000000) (55419371617/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-906070069/5000000000) (-1280711687/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (9624207093/2500000000) (3940829993/1000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1334148581/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (18734683383/10000000000) := isub (1334148581/5000000000) (18734683383/10000000000) (isub (10519149273/2500000000) (11446302351/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-116673/15625000) (-24238177/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (31334512029/10000000000) (1283757969/400000000) hT hi17 (by norm_num)
  have hY := iadd (31259841309/10000000000) (32045472871/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (703763913/5000000000) (1067143937/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-561423391/5000000000) (-539592493/5000000000) hM hi17 (by norm_num)
  have hYI := isub (621678203/2500000000) (50892729/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-383859987259/2000000000) (-1917126746773/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2162055969/5000000000) (6489715577/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-29587717463/10000000000) (-780047233/400000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1958407/20000000) (1504403871/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-28608513963/10000000000) (-8998388477/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10996311/2500000000) (20008949/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-444919691443/10000000000) (-27133565933/625000000) hw hi17 (by norm_num)
  have hZI := isub (108545260043/2500000000) (111254934047/2500000000) g3 g4 (by norm_num)
  have hPR2 : (10406637433/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (9323326733/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1584034133/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (19672796273/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10406637433/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1584034133/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (33/64) (67/128) (14177/1024) (1946435/8388608) (10406637433/5000000000) (1584034133/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (56677/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (56677/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19642751376323194309/2048000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (19642751376323194309/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462763/1048576) (3468693/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6769/2048) (2965/1048576) (by norm_num) hx2
  have hc2r : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232732063/1250000000) := cos_encl2 _ (6769/2048) (isub (-4935552923/5000000000) (-1232732063/1250000000) (imul_py (-4933250449/5000000000) (-2466615363/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1151237/2500000000) (1151237/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160063991/1000000000) := sin_encl2 _ (6769/2048) (iadd (-828222167/5000000000) (-160063991/1000000000) (imul_py (-814272689/5000000000) (-814269433/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-6974739/2500000000) (6974739/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232732063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-160063991/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1716862507/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6823958861/10000000000) := imul_px (-1716862507/2500000000) (-6823958861/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-144051093/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-221514091/2000000000) := imul_px (-144051093/1250000000) (-221514091/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (783137493/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3176041139/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-144051093/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-221514091/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62266048684892856323/4096000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (62266048684892856323/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2754593/1048576) (2763743/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5389/2048) (4575/1048576) (by norm_num) hx3
  have hc3r : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435242847/500000000) := cos_encl2 _ (5389/2048) (isub (-8747557589/10000000000) (-435242847/500000000) (imul_py (-4363124397/5000000000) (-1745233147/2000000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-4261759/2000000000) (4261759/2000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (615247959/1250000000) := sin_encl2 _ (5389/2048) (iadd (4845790889/10000000000) (615247959/1250000000) (imul_nn (4883864037/10000000000) (1220977631/2500000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-9518287/2500000000) (9518287/2500000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-435242847/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (615247959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4922024661/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-242806813/500000000) := imul_px (-4922024661/10000000000) (-242806813/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1351648913/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (692368263/2500000000) := imul_nn (1351648913/5000000000) (692368263/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1789474689/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1680095121/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (775444541/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1661902597/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3928550275262122403/204800000000000000) := imul_nn (19632007594986123717/1024000000000000000) (3928550275262122403/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (349123/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (671/2048) (5571/1048576) (by norm_num) hx4
  have hc4r : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371288093/2500000000) := cos_encl2 _ (671/2048) (isub (1890164823/2000000000) (2371288093/2500000000) (imul_nn (9467921429/10000000000) (4734027529/5000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-8548657/5000000000) (8548657/5000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3268366631/10000000000) := sin_encl2 _ (671/2048) (iadd (3167715179/10000000000) (3268366631/10000000000) (imul_nn (643603639/2000000000) (643612723/2000000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-6287877/1250000000) (6287877/1250000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371288093/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3268366631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4525068657/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (918192313/2000000000) := imul_nn (4525068657/10000000000) (918192313/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (189588343/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (49435637/312500000) := imul_nn (189588343/1250000000) (49435637/312500000) hp4 hs4 (by norm_num)
  have hS4 : (170974623/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (727716611/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1533797913/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3243842981/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9121811256307792823/409600000000000000) := imul_nn (45584109993844588941/2048000000000000000) (9121811256307792823/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786935/524288) (1793481/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6993/2048) (3273/524288) (by norm_num) hx5
  have hc5r : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9612759617/10000000000) := cos_encl2 _ (6993/2048) (isub (-120582573/125000000) (-9612759617/10000000000) (imul_py (-1203722069/1250000000) (-1925917781/2000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-2103661/1250000000) (2103661/1250000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2635643389/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2755928537/10000000000) (-2635643389/10000000000) (imul_py (-2695812229/10000000000) (-2695759697/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-15029077/2500000000) (15029077/2500000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9612759617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2635643389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1038598247/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2044043333/5000000000) := imul_px (-1038598247/2500000000) (-2044043333/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1186864103/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1120878813/10000000000) := imul_px (-1186864103/10000000000) (-1120878813/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-70939951/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-588610111/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1880731723/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (265370521/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20310310287497783153/819200000000000000) := imul_nn (50748003446919748083/2048000000000000000) (20310310287497783153/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3108891/524288) (3116005/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6079/1024) (3557/524288) (by norm_num) hx6
  have hc6r : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9428171967/10000000000) := cos_encl2 _ (6079/1024) (isub (9381853871/10000000000) (9428171967/10000000000) (imul_nn (2351226173/2500000000) (4702560573/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-23050821/10000000000) (23050821/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833428719/2500000000) := sin_encl2 _ (6079/1024) (iadd (-692282003/2000000000) (-833428719/2500000000) (imul_py (-3397601543/10000000000) (-849380837/2500000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-7976059/1250000000) (7976059/1250000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9428171967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-833428719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3621559789/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3690745469/10000000000) := imul_nn (3621559789/10000000000) (3690745469/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-677500547/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-643436143/5000000000) := imul_px (-677500547/5000000000) (-643436143/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2202760769/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2513525247/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (525730629/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (418045941/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27572087379514618527/1024000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (27572087379514618527/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (932267/524288) (940117/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3657/2048) (3925/524288) (by norm_num) hx7
  have hc7r : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1029394637/5000000000) := cos_encl2 _ (3657/2048) (isub (-551283371/2500000000) (-1029394637/5000000000) (imul_py (-532997813/2500000000) (-1065965753/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-9142779/1250000000) (9142779/1250000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9786048501/10000000000) := sin_encl2 _ (3657/2048) (iadd (4876926539/5000000000) (9786048501/10000000000) (imul_nn (9769813897/10000000000) (4885043841/5000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-15960819/10000000000) (15960819/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1029394637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9786048501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-159260847/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-146447967/2000000000) := imul_px (-159260847/2000000000) (-146447967/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1734553377/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (706775523/2000000000) := imul_nn (1734553377/5000000000) (706775523/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (703228267/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (445321353/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3994837383/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4369969497/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117856508257838564179/4096000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (117856508257838564179/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800877/1048576) (3817683/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (465/128) (8403/1048576) (by norm_num) hx8
  have hc8r : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4389748543/5000000000) := cos_encl2 _ (465/128) (isub (-8855382001/10000000000) (-4389748543/5000000000) (imul_py (-881758111/1000000000) (-8817297977/10000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-37800891/10000000000) (37800891/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4646205347/10000000000) := sin_encl2 _ (465/128) (iadd (-4787680157/10000000000) (-4646205347/10000000000) (imul_py (-1179254621/2500000000) (-235843351/500000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-70661673/10000000000) (70661673/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4389748543/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4646205347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2981922427/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-145436329/500000000) := imul_px (-2981922427/10000000000) (-145436329/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-80609119/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-769664871/5000000000) := imul_px (-80609119/500000000) (-769664871/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1575465893/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-70465073/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2382655003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (566127951/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124532097369735440147/4096000000000000000) := imul_nn (15557997925966812183/512000000000000000) (124532097369735440147/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2754507/524288) (2763317/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10777/2048) (4405/524288) (by norm_num) hx9
  have hc9r : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (66211963/125000000) := cos_encl2 _ (10777/2048) (isub (5153500611/10000000000) (66211963/125000000) (imul_nn (5225136609/10000000000) (2612660521/5000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-35817999/5000000000) (35817999/5000000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8481992693/10000000000) := sin_encl2 _ (10777/2048) (iadd (-8570098577/10000000000) (-8481992693/10000000000) (imul_py (-1705239221/2000000000) (-1705179033/2000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-5487809/1250000000) (5487809/1250000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (66211963/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8481992693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (100239933/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (6550891/39062500) := imul_nn (100239933/625000000) (6550891/39062500) hp9 hc9 (by norm_num)
  have hi9 : (-2713311811/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-164981911/625000000) := imul_px (-2713311811/10000000000) (-164981911/625000000) hp9 hs9 (by norm_num)
  have hS9 : (5674607/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (34349183/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-41332101/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (190929179/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65251807657837050513/2048000000000000000) := imul_nn (6521611758884385453/204800000000000000) (65251807657837050513/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (224255/524288) (233473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (447/1024) (4609/524288) (by norm_num) hx10
  have hc10r : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099437449/10000000000) := cos_encl2 _ (447/1024) (isub (4512376167/5000000000) (9099437449/10000000000) (imul_nn (1812383961/2000000000) (4531134989/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-37167471/10000000000) (37167471/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (215379043/500000000) := sin_encl2 _ (447/1024) (iadd (4148085203/10000000000) (215379043/500000000) (imul_nn (2113875673/5000000000) (4227914717/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-79666143/10000000000) (79666143/10000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9099437449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (215379043/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (265573681/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (68158069/250000000) := imul_nn (265573681/1000000000) (68158069/250000000) hp10 hc10 (by norm_num)
  have hi10 : (1220667577/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (645306691/5000000000) := imul_nn (1220667577/10000000000) (645306691/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (536821969/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (409488711/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (890010769/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1481542561/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (135905510376443829051/4096000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (135905510376443829051/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1830425/1048576) (1849831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1797/1024) (9703/1048576) (by norm_num) hx11
  have hc11r : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739435399/10000000000) := cos_encl2 _ (1797/1024) (isub (-960728421/5000000000) (-1739435399/10000000000) (imul_py (-915242653/5000000000) (-366081387/2000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-5685721/625000000) (5685721/625000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9847977183/10000000000) := sin_encl2 _ (1797/1024) (iadd (9813679479/10000000000) (9847977183/10000000000) (imul_nn (9830617879/10000000000) (9831038783/10000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-21173/12500000) (21173/12500000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1739435399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9847977183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-547679959/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-486595629/10000000000) := imul_px (-547679959/10000000000) (-486595629/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2745312387/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2807005403/10000000000) := imul_nn (2745312387/10000000000) (2807005403/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1068214943/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2789314059/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (908830789/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1072136991/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140837054190085088561/4096000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (140837054190085088561/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092109/1048576) (3112307/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6059/2048) (10099/1048576) (by norm_num) hx12
  have hc12r : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814854013/10000000000) := cos_encl2 _ (6059/2048) (isub (-2462595491/2500000000) (-9814854013/10000000000) (imul_py (-9832846011/10000000000) (-4916194983/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-17535953/10000000000) (17535953/10000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957727047/5000000000) := sin_encl2 _ (6059/2048) (iadd (1725966281/10000000000) (957727047/5000000000) (imul_nn (455166991/2500000000) (1820752411/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-94701683/10000000000) (94701683/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9814854013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (957727047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-536536593/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2621612797/10000000000) := imul_px (-536536593/2000000000) (-2621612797/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (18440683/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (521660591/10000000000) := imul_nn (18440683/400000000) (521660591/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-546253079/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (83850631/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4096340231/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (962041711/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14537363473289814511/409600000000000000) := imul_nn (72647060651356545477/2048000000000000000) (14537363473289814511/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253177/1048576) (4273671/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8327/2048) (10247/1048576) (by norm_num) hx13
  have hc13r : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2972720587/5000000000) := cos_encl2 _ (8327/2048) (isub (-1525434163/2500000000) (-2972720587/5000000000) (imul_py (-6023732727/10000000000) (-6023445099/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-3120157/400000000) (3120157/400000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396144923/500000000) := sin_encl2 _ (8327/2048) (iadd (-502563191/625000000) (-396144923/500000000) (imul_py (-498884083/625000000) (-1995441047/2500000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-919777/156250000) (919777/156250000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2972720587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-396144923/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1593580559/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1521953809/10000000000) := imul_px (-1593580559/10000000000) (-1521953809/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-525014419/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-507039139/2500000000) := imul_px (-525014419/2500000000) (-507039139/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1069916819/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1354252547/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (399256511/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2782051999/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18696731533831830863/512000000000000000) := imul_nn (934325259333329817/25600000000000000) (18696731533831830863/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1331993/262144) (1337319/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10427/2048) (2663/262144) (by norm_num) hx14
  have hc14r : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (151741951/400000000) := cos_encl2 _ (10427/2048) (isub (90114977/250000000) (151741951/400000000) (imul_nn (924744623/2500000000) (3699169363/10000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-23594853/2500000000) (23594853/2500000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370103631/400000000) := sin_encl2 _ (10427/2048) (iadd (-9328226467/10000000000) (-370103631/400000000) (imul_py (-9290648311/10000000000) (-9290168931/10000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-9394539/2500000000) (9394539/2500000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (151741951/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-370103631/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (887107333/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (190611693/2000000000) := imul_nn (887107333/10000000000) (190611693/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2343543137/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-284637797/1250000000) := imul_px (-2343543137/10000000000) (-284637797/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-250545261/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-200597041/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-173630291/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (504949623/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (599547504874689943/16000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (599547504874689943/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3164089/524288) (3174983/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12381/2048) (5447/524288) (by norm_num) hx15
  have hc15r : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217889419/1250000000) := cos_encl2 _ (12381/2048) (isub (4846824299/5000000000) (1217889419/1250000000) (imul_nn (9718119721/10000000000) (9718644229/10000000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-24471123/10000000000) (24471123/10000000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563578073/2500000000) := sin_encl2 _ (12381/2048) (iadd (-2456379779/10000000000) (-563578073/2500000000) (imul_py (-588852399/2500000000) (-94211299/400000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-100970183/10000000000) (100970183/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1217889419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-563578073/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1149895921/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2360955789/10000000000) := imul_nn (1149895921/5000000000) (2360955789/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-2325121/39062500) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-267414739/5000000000) := imul_px (-2325121/39062500) (-267414739/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1047065537/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1959761707/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-471245779/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-5975971/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39285502752608698413/1024000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (39285502752608698413/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675963/1048576) (698245/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (671/1024) (11141/1048576) (by norm_num) hx16
  have hc16r : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3996779413/5000000000) := cos_encl2 _ (671/1024) (isub (1965905067/2500000000) (3996779413/5000000000) (imul_nn (7928365779/10000000000) (1585762663/2000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-64745511/10000000000) (64745511/10000000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6178003431/10000000000) := sin_encl2 _ (671/1024) (iadd (6009174003/10000000000) (6178003431/10000000000) (imul_nn (3046708369/5000000000) (761720087/1250000000) pt90.2 hd16.1 (by norm_num)) (imul_px (-16848547/2000000000) (16848547/2000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1965905067/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3996779413/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6009174003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6178003431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1802741617/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (468164973/2500000000) := imul_nn (1802741617/10000000000) (468164973/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1377608237/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (361831929/2500000000) := imul_nn (1377608237/10000000000) (361831929/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1424903577/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3832421599/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (435116679/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1417447861/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1826388419/10000000000) (-1335847103/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1504371301/2500000000) (9806725149/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1802741617/625000000) (468164973/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (33034962657/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (48240161467/10000000000) := iadd (33034962657/10000000000) (48240161467/10000000000) (iadd (838219357/2000000000) (3655520639/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39411664073/10000000000) (53029823967/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-675502497/10000000000) (-203960943/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (1377608237/625000000) (361831929/156250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (411459539/250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1978974667/625000000) := isub (411459539/250000000) (1978974667/625000000) (isub (4951953127/1250000000) (419572863/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-22310987/250000000) (-211258783/2500000000) hM hr16 (by norm_num)
  have u2 := imul_nn (19051756883/10000000000) (20026902579/10000000000) hT hi16 (by norm_num)
  have hY := iadd (18159317403/10000000000) (19181867447/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24931177157/10000000000) (25912291187/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-137948423/2000000000) (-645753861/10000000000) hM hi16 (by norm_num)
  have hYI := isub (12788465509/5000000000) (13301016651/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-958600604833/5000000000) (-119689322859/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (6482620239/10000000000) (8648223877/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-11219580657/312500000) (-69046055497/2000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (893051103/10000000000) (312920353/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-358133529921/10000000000) (-343978596073/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1168648929/10000000000) (8097591/50000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-27748184479/1000000000) (-131907997641/5000000000) hw hi16 (by norm_num)
  have hZI := isub (264984644211/10000000000) (27910136299/1000000000) g3 g4 (by norm_num)
  have hPR2 : (21578750131/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (37368947579/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (283593329/625000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (1270548881/625000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21578750131/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (283593329/625000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (67/128) (17/32) (56677/4096) (3930417/16777216) (21578750131/10000000000) (283593329/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56677/4096) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56677/4096) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (19642751376271618239/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (19642751376271618239/2048000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1734263/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1695/512) (1417/524288) (by norm_num) hx2
  have hc2r : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4926515447/5000000000) := cos_encl2 _ (1695/512) (isub (-9862156207/10000000000) (-4926515447/5000000000) (imul_py (-9857611553/10000000000) (-2464393887/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2272327/5000000000) (2272327/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827433547/5000000000) := sin_encl2 _ (1695/512) (iadd (-1708157829/10000000000) (-827433547/5000000000) (imul_py (-1681515533/10000000000) (-168150939/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-3330287/1250000000) (3330287/1250000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4926515447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-827433547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3430611827/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3408925969/5000000000) := imul_px (-3430611827/5000000000) (-3408925969/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-59419323/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-229018643/2000000000) := imul_px (-59419323/500000000) (-229018643/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1569388173/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1591074031/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-59419323/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-229018643/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (31133024342394823753/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (31133024342394823753/2048000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (172707/65536) (173277/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2703/1024) (285/65536) (by norm_num) hx3
  have hc3r : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4372740937/5000000000) := cos_encl2 _ (2703/1024) (isub (-2196852793/2500000000) (-4372740937/5000000000) (imul_py (-8766487971/10000000000) (-350656203/400000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20923201/10000000000) (20923201/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1212357931/2500000000) := sin_encl2 _ (2703/1024) (iadd (1193284903/2500000000) (1212357931/2500000000) (imul_nn (120281573/250000000) (37588347/78125000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9530827/2500000000) (9530827/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4372740937/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1212357931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2472224621/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2439399747/5000000000) := imul_px (-2472224621/5000000000) (-2439399747/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2662768211/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (545729989/2000000000) := imul_nn (2662768211/10000000000) (545729989/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-28213639/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-212081429/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1474381751/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (158355673/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (39285502752569591283/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (39285502752569591283/2048000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (43577/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (173/512) (711/131072) (by norm_num) hx4
  have hc4r : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9452542263/10000000000) := cos_encl2 _ (173/512) (isub (9416439269/10000000000) (9452542263/10000000000) (imul_nn (4717210681/5000000000) (943456017/1000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-17982093/10000000000) (17982093/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683077527/5000000000) := sin_encl2 _ (173/512) (iadd (652750149/2000000000) (1683077527/5000000000) (imul_nn (3314928513/10000000000) (1657488643/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-6397221/1250000000) (6397221/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9452542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1683077527/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4508605141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1143794441/2500000000) := imul_nn (4508605141/10000000000) (1143794441/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (390672179/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (325854301/2000000000) := imul_nn (390672179/2500000000) (325854301/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (540586449/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (719631583/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3037070467/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (642565647/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (91218112562974606059/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (91218112562974606059/4096000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1793321/524288) (1799895/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3509/1024) (3287/524288) (by norm_num) hx5
  have hc5r : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2394581617/2500000000) := cos_encl2 _ (3509/1024) (isub (-9613789017/10000000000) (-2394581617/2500000000) (imul_py (-239903801/250000000) (-1919192689/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-17636977/10000000000) (17636977/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-275294151/1000000000) := sin_encl2 _ (3509/1024) (iadd (-574664417/2000000000) (-275294151/1000000000) (imul_py (-1406579721/5000000000) (-2813104153/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60162643/10000000000) (60162643/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2394581617/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-275294151/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4140260143/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1018360759/2500000000) := imul_px (-4140260143/10000000000) (-1018360759/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-247484127/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-58538151/500000000) := imul_px (-247484127/2000000000) (-58538151/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-718663949/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-37341147/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (224956229/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (408413043/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (101551551437385536917/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (101551551437385536917/4096000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6232003/1048576) (6246461/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6093/1024) (7229/1048576) (by norm_num) hx6
  have hc6r : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9473227093/10000000000) := cos_encl2 _ (6093/1024) (isub (4713966451/5000000000) (9473227093/10000000000) (imul_nn (4725233851/5000000000) (9450692293/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-56337/25000000) (56337/25000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-640694113/2000000000) := sin_encl2 _ (6093/1024) (iadd (-3333856501/10000000000) (-640694113/2000000000) (imul_py (-3268702373/10000000000) (-3268624693/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-4072133/625000000) (4072133/625000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9473227093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-640694113/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3639347101/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (927095679/2500000000) := imul_nn (3639347101/10000000000) (927095679/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1305069087/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1236595703/10000000000) := imul_px (-1305069087/10000000000) (-1236595703/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2202019203/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (628366503/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (98916149/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (100683689/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (110288349517955038583/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (110288349517955038583/4096000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1879811/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3687/2048) (7933/1048576) (by norm_num) hx7
  have hc7r : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100568713/5000000000) := cos_encl2 _ (3687/2048) (isub (-2348545307/10000000000) (-1100568713/5000000000) (imul_py (-2274873919/10000000000) (-1137404407/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-18417847/2500000000) (18417847/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1951004163/2000000000) := sin_encl2 _ (3687/2048) (iadd (9720321023/10000000000) (1951004163/2000000000) (imul_nn (4868765789/5000000000) (486890513/500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-3442111/2000000000) (3442111/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1100568713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1951004163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-84809223/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-782868129/10000000000) := imul_px (-84809223/1000000000) (-782868129/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3457180567/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (55041767/156250000) := imul_nn (3457180567/10000000000) (55041767/156250000) hp7 hs7 (by norm_num)
  have hS7 : (1353926973/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1730597883/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (123492541/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (21640713/50000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (117856508257735071977/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (117856508257735071977/4096000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3817673/1048576) (3834679/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7473/2048) (8503/1048576) (by norm_num) hx8
  have hc8r : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8700747847/10000000000) := cos_encl2 _ (7473/2048) (isub (-8779830957/10000000000) (-8700747847/10000000000) (imul_py (-874043309/1000000000) (-4370072857/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39397867/10000000000) (39397867/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478744343/1000000000) := sin_encl2 _ (7473/2048) (iadd (-2464678569/5000000000) (-478744343/1000000000) (imul_py (-971696031/2000000000) (-4858320413/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-70876983/10000000000) (70876983/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8700747847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-478744343/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-29564817/100000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1441318123/5000000000) := imul_px (-29564817/100000000) (-1441318123/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-331978013/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1586123193/10000000000) := imul_px (-331978013/2000000000) (-1586123193/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1602554727/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1152038363/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2291871247/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2742019407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (31133024342407972817/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (31133024342407972817/1024000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5526393/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10811/2048) (8839/1048576) (by norm_num) hx9
  have hc9r : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2718636669/5000000000) := cos_encl2 _ (10811/2048) (isub (2647410659/5000000000) (2718636669/5000000000) (imul_nn (2682976001/5000000000) (2683071327/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-17782671/2500000000) (17782671/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1678548563/2000000000) := sin_encl2 _ (10811/2048) (iadd (-2120877677/2500000000) (-1678548563/2000000000) (imul_py (-4219138331/5000000000) (-8437976861/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-22617023/5000000000) (22617023/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2718636669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1678548563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1647819839/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1721452541/10000000000) := imul_nn (1647819839/10000000000) (1721452541/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-167868619/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-261193481/1000000000) := imul_px (-167868619/625000000) (-261193481/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (5658139/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (284707089/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-394026657/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (130084597/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (13050361531557049547/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (13050361531557049547/409600000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (466935/1048576) (485385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (465/1024) (9225/1048576) (by norm_num) hx10
  have hc10r : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9025146273/10000000000) := cos_encl2 _ (465/1024) (isub (4473807927/5000000000) (9025146273/10000000000) (imul_nn (1123275897/1250000000) (8986554951/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19295661/5000000000) (19295661/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232805789/5000000000) := sin_encl2 _ (465/1024) (iadd (67301887/156250000) (2232805789/5000000000) (imul_nn (2193190647/5000000000) (1096637763/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-39530263/5000000000) (39530263/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9025146273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232805789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1316518831/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (676016013/2500000000) := imul_nn (1316518831/5000000000) (676016013/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1267526231/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (668980833/5000000000) := imul_nn (1267526231/10000000000) (668980833/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1339151387/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (327347823/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (436749787/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1468046263/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (67952755188170083409/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (67952755188170083409/2048000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (462455/262144) (467337/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (227/128) (2441/262144) (by norm_num) hx11
  have hc11r : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240159113/1250000000) := cos_encl2 _ (227/128) (isub (-525945763/2500000000) (-240159113/1250000000) (imul_py (-402514321/2000000000) (-2012484351/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-91211447/10000000000) (91211447/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1962824963/2000000000) := sin_encl2 _ (227/128) (iadd (4888109659/5000000000) (1962824963/2000000000) (imul_nn (9794959733/10000000000) (24488461/25000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-3748083/2000000000) (3748083/2000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-240159113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1962824963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-299824537/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-537463477/10000000000) := imul_px (-299824537/5000000000) (-537463477/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2734833153/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2797356337/10000000000) := imul_nn (2734833153/10000000000) (2797356337/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (20786537/100000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2736014753/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3608332727/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (21327013/50000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (140837054189981369651/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (140837054189981369651/4096000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3112295/1048576) (3132057/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3049/1024) (9881/1048576) (by norm_num) hx12
  have hc12r : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924952833/5000000000) := cos_encl2 _ (3049/1024) (isub (-395244943/400000000) (-4924952833/5000000000) (imul_py (-1973146727/2000000000) (-4932647803/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-769497/500000000) (769497/500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (863077179/5000000000) := sin_encl2 _ (3049/1024) (iadd (1540147179/10000000000) (863077179/5000000000) (imul_nn (102069657/625000000) (65327481/400000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-92967333/10000000000) (92967333/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924952833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (863077179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2691055229/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2630975327/10000000000) := imul_px (-2691055229/10000000000) (-2630975327/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (102845889/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (3760849/80000000) := imul_nn (102845889/2500000000) (3760849/80000000) hp12 hs12 (by norm_num)
  have hS12 : (-612401529/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (52519713/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4019716283/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (189420349/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (145373634732794369523/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (145373634732794369523/4096000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1068415/262144) (1073537/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8367/2048) (2561/262144) (by norm_num) hx13
  have hc13r : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1446824243/2500000000) := cos_encl2 _ (8367/2048) (isub (-594580799/1000000000) (-1446824243/2500000000) (imul_py (-366668279/625000000) (-2933206249/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-39557763/5000000000) (39557763/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1608113139/2000000000) := sin_encl2 _ (8367/2048) (iadd (-509723797/625000000) (-1608113139/2000000000) (imul_py (-8098266453/10000000000) (-4048939997/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-57314299/10000000000) (57314299/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1446824243/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1608113139/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-776428463/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-740735499/5000000000) := imul_px (-776428463/5000000000) (-740735499/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-266247457/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1029138901/5000000000) := imul_px (-266247457/1250000000) (-1029138901/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-433051691/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-344107893/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1889736627/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2677230923/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (1869673153381885183/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (1869673153381885183/51200000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5348915/1048576) (5370317/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2617/512) (10701/1048576) (by norm_num) hx14
  have hc14r : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3978448967/10000000000) := cos_encl2 _ (2617/512) (isub (1895084487/5000000000) (3978448967/10000000000) (imul_nn (485525979/1250000000) (3884410109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47019429/5000000000) (47019429/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73396917/80000000) := sin_encl2 _ (2617/512) (iadd (-2313594343/2500000000) (-73396917/80000000) (imul_py (-4607367961/5000000000) (-368570243/400000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-792829/200000000) (792829/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3978448967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-73396917/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (466388441/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (499755597/5000000000) := imul_nn (466388441/5000000000) (499755597/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-290623741/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-225791211/1000000000) := imul_px (-290623741/1250000000) (-225791211/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1232481573/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-188460189/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-435253301/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (419318813/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (153484161247816736467/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (153484161247816736467/4096000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6349695/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12423/2048) (10881/1048576) (by norm_num) hx15
  have hc15r : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893635123/5000000000) := cos_encl2 _ (12423/2048) (isub (9742007059/10000000000) (4893635123/5000000000) (imul_nn (9764375779/10000000000) (4882450763/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-279609/125000000) (279609/125000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054174379/10000000000) := sin_encl2 _ (12423/2048) (iadd (-564237461/2500000000) (-2054174379/10000000000) (imul_py (-1077810071/5000000000) (-2155504081/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50664851/5000000000) (50664851/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4893635123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054174379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (577816189/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2371655421/10000000000) := imul_nn (577816189/2500000000) (2371655421/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-546905031/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-4873473/100000000) := imul_px (-546905031/10000000000) (-4873473/100000000) hp15 hs15 (by norm_num)
  have hS15 : (1078783183/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1994735043/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-245539583/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-68028487/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (78571005505165424017/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (78571005505165424017/2048000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (348983/524288) (360137/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1385/2048) (5577/524288) (by norm_num) hx16
  have hc16r : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (786570743/1000000000) := cos_encl2 _ (1385/2048) (isub (3866055619/5000000000) (786570743/1000000000) (imul_nn (974836089/1250000000) (1949782489/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-33288737/5000000000) (33288737/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585460251/2500000000) := sin_encl2 _ (1385/2048) (iadd (6175563789/10000000000) (1585460251/2500000000) (imul_nn (1251705069/2000000000) (782359931/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-20740389/2500000000) (20740389/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (786570743/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1585460251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (88629653/500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (460677001/2500000000) := imul_nn (88629653/500000000) (460677001/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1415753237/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (742855063/5000000000) := imul_nn (1415753237/10000000000) (742855063/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2851376243/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3837443047/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (86718981/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1417681639/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp93 rp94 h1 h2
  have hx17r : (40144508175255219463/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (40144508175255219463/1024000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (788693/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3103/2048) (5675/524288) (by norm_num) hx17
  have hc17r : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (664383149/10000000000) := cos_encl2 _ (3103/2048) (isub (224100867/5000000000) (664383149/10000000000) (imul_nn (278138073/5000000000) (556308737/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-27018603/2500000000) (27018603/2500000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995267819/5000000000) := sin_encl2 _ (3103/2048) (iadd (9977907529/10000000000) (4995267819/5000000000) (imul_nn (1247991141/1250000000) (9984514039/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6021599/10000000000) (6021599/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224100867/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (664383149/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9977907529/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4995267819/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (310919/31250000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (30156833/2000000000) := imul_nn (310919/31250000) (30156833/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1107473111/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1133694143/5000000000) := imul_nn (1107473111/5000000000) (1133694143/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2950870323/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (997056803/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2648541127/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (147402797/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1900639531/10000000000) (-1383220463/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (36648282581/10000000000) (12754696369/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (5285623/31250000) (512666161/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (3643904241/1000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (26099447909/5000000000) := iadd (3643904241/1000000000) (26099447909/5000000000) (iadd (694952861/200000000) (49635565013/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5103957437/1250000000) (2760795761/500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1756166137/10000000000) (-1241503653/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (18827042887/5000000000) (19272800431/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3527562287/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (19317995583/10000000000) := isub (3527562287/10000000000) (19317995583/10000000000) (isub (42073163149/10000000000) (56972081357/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-71858079/10000000000) (-932757/200000000) hM hr17 (by norm_num)
  have u2 := imul_nn (6129712257/2000000000) (31391370831/10000000000) hT hi17 (by norm_num)
  have hY := iadd (15288351603/5000000000) (31344732981/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (55068613/400000000) (417513107/2000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1080552231/10000000000) (-1038256041/10000000000) hM hi17 (by norm_num)
  have hYI := isub (1207485683/5000000000) (1584058883/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959648137093/5000000000) (-239640385583/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (6486167907/10000000000) (4326477051/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2893994861/1000000000) (-3814847951/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (143665131/1000000000) (980980339/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-275032973/100000000) (-17112279077/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6453353/1000000000) (65236423/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-217589494473/5000000000) (-106158113337/2500000000) hw hi17 (by norm_num)
  have hZI := isub (212348493439/5000000000) (13603420681/312500000) g3 g4 (by norm_num)
  have hPR2 : (10315927917/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (7365332099/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2012675689/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (20244379811/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10315927917/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2012675689/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (67/128) (17/32) (14177/1024) (1903825/8388608) (10315927917/5000000000) (2012675689/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3483587457/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-138460069/200000000) := imul_px (-3483587457/5000000000) (-138460069/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-1245034839/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-600651219/5000000000) := imul_px (-1245034839/10000000000) (-600651219/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1516412543/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (61539931/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1245034839/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-600651219/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-509607941/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1257239863/2500000000) := imul_px (-509607941/1000000000) (-1257239863/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1345221169/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (344718113/1250000000) := imul_nn (1345221169/5000000000) (344718113/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-515813581/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-975981451/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1445407499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (778221233/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4639518387/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4708300319/10000000000) := imul_nn (4639518387/10000000000) (4708300319/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (416221783/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (866545553/5000000000) := imul_nn (416221783/2500000000) (866545553/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2576264063/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2756337417/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3110294631/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (822383393/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2142051789/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4214195179/10000000000) := imul_px (-2142051789/5000000000) (-4214195179/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1337292837/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-633697389/5000000000) := imul_px (-1337292837/10000000000) (-633697389/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-341567903/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-728928881/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (886500897/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1011069397/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3813283007/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (777018341/2000000000) := imul_nn (3813283007/10000000000) (777018341/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-81795321/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1236946367/10000000000) := imul_px (-81795321/625000000) (-1236946367/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (526360873/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2427233943/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (232138329/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (785192427/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-471614311/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-874217937/10000000000) := imul_px (-471614311/5000000000) (-874217937/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (720968767/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1837025247/5000000000) := imul_nn (720968767/2000000000) (1837025247/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (116221487/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (776508003/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4069120493/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4459242921/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-384639249/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-74991171/250000000) := imul_px (-384639249/1250000000) (-74991171/250000000) hp8 hc8 (by norm_num)
  have hi8 : (-223787029/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-85659897/500000000) := imul_px (-223787029/1250000000) (-85659897/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-957449561/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-723315417/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2278824261/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2746044981/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (890365097/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (74347851/400000000) := imul_nn (890365097/5000000000) (74347851/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-279819883/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1359981379/5000000000) := imul_px (-279819883/1000000000) (-1359981379/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-4192779/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (412065441/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-519374569/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (26082223/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (550802679/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (565967469/2000000000) := imul_nn (550802679/2000000000) (565967469/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (693225567/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1462096443/10000000000) := imul_nn (693225567/5000000000) (1462096443/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2619844467/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1620951393/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (173415313/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (744089333/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-687222627/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-62114113/1000000000) := imul_px (-687222627/10000000000) (-62114113/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (720317679/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2948068611/10000000000) := imul_nn (720317679/2500000000) (2948068611/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (24157773/125000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (327595207/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3748347281/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4436247277/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt125.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2860288171/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1398621347/5000000000) := imul_px (-2860288171/10000000000) (-1398621347/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (383449721/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (111522899/2500000000) := imul_nn (383449721/10000000000) (111522899/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-927666331/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-88240519/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2065898501/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4882338873/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1605473233/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-76469853/500000000) := imul_px (-1605473233/10000000000) (-76469853/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2293058913/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-221676949/1000000000) := imul_px (-2293058913/10000000000) (-221676949/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-633284891/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-852939049/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1838738089/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2665569383/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (207876279/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1111013057/10000000000) := imul_nn (207876279/2000000000) (1111013057/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2453099307/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-9301419/39062500) := imul_px (-2453099307/10000000000) (-9301419/39062500) hp14 hs14 (by norm_num)
  have hS14 : (-1493758169/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-594865041/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-307180609/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (284406119/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1236951857/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2537403007/10000000000) := imul_nn (1236951857/5000000000) (2537403007/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-5310043/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-468470227/10000000000) := imul_px (-5310043/100000000) (-468470227/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (196029109/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (971268983/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-572682759/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-46016027/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39328477877803428891/1024000000000000000) := imul_nn (19653495157590031517/512000000000000000) (39328477877803428891/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719969/1048576) (742303/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (357/512) (11167/1048576) (by norm_num) hx16
  have hc16r : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (241699773/312500000) := cos_encl2 _ (357/512) (isub (474824357/625000000) (241699773/312500000) (imul_nn (3832786931/5000000000) (3833004293/5000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-1367683/200000000) (1367683/200000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502879709/10000000000) := sin_encl2 _ (357/512) (iadd (6339234479/10000000000) (6502879709/10000000000) (imul_nn (3210437513/5000000000) (3210619581/5000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-81640547/10000000000) (81640547/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (241699773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6502879709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1858598171/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1933599107/10000000000) := imul_nn (1858598171/10000000000) (1933599107/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1550848413/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1625720703/10000000000) := imul_nn (1550848413/10000000000) (1625720703/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (709685929/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3876137073/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (81096579/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (288331319/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160753691928456421029/4096000000000000000) := imul_nn (10041616394667911963/256000000000000000) (160753691928456421029/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (799979/524288) (811285/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3147/2048) (5653/524288) (by norm_num) hx17
  have hc17r : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449445269/10000000000) := cos_encl2 _ (3147/2048) (isub (29238311/1250000000) (449445269/10000000000) (imul_nn (341665947/10000000000) (34168581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-107759459/10000000000) (107759459/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (624865311/625000000) := sin_encl2 _ (3147/2048) (iadd (39959583/40000000) (624865311/625000000) (imul_nn (999357989/1000000000) (2498540209/2500000000) pt140.2 hd17.1 (by norm_num)) (imul_px (-184207/500000000) (184207/500000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (449445269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (624865311/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (13872179/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (21801311/2000000000) := imul_nn (13872179/2500000000) (21801311/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1184931849/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2424835029/10000000000) := imul_nn (1184931849/5000000000) (2424835029/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (180889527/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (996285907/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2775346593/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (483311453/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (5122100051460073831/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8199840158566064367/204800000000000000) := imul_nn (5122100051460073831/128000000000000000) (8199840158566064367/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1214813/524288) (1226403/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (5795/524288) (by norm_num) hx18
  have hc18r : (-3475073513/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6789087637/10000000000) := cos_encl2 _ (149/64) (isub (-3475073513/5000000000) (-6789087637/10000000000) (imul_py (-1373965431/2000000000) (-1717351877/2500000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-80319871/10000000000) (80319871/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (898795111/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7342670353/10000000000) := sin_encl2 _ (149/64) (iadd (898795111/1250000000) (7342670353/10000000000) (imul_nn (3633146837/5000000000) (7266737567/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-37966393/5000000000) (37966393/5000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3475073513/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6789087637/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (898795111/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7342670353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1638166303/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1564473043/10000000000) := imul_px (-1638166303/10000000000) (-1564473043/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (414235549/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (27041953/156250000) := imul_nn (414235549/2500000000) (27041953/156250000) hp18 hs18 (by norm_num)
  have hS18 : (1256066129/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (484134117/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4432288789/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (699647077/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1210335293/10000000000) (-618220047/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (61363826329/10000000000) (15506748243/2000000000) hT hI18 (by norm_num)
  have e3 := icmul (-14743496727/5000000000) (-14080257387/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (15333248791/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (24377503197/5000000000) := iadd (15333248791/5000000000) (24377503197/5000000000) (iadd (15038372759/2500000000) (4807220073/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (173898921/100000000) (33531842853/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-699647077/2500000000) (-1090758569/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (3728119941/1250000000) (243377577/78125000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-5790460309/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (6505471633/10000000000) := isub (-5790460309/5000000000) (6505471633/10000000000) (isub (9785704619/5000000000) (36330431161/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (30800563/400000000) (51192697/625000000) hM hr18 (by norm_num)
  have u2 := imul_nn (22939911633/10000000000) (23973958927/10000000000) hT hi18 (by norm_num)
  have hY := iadd (5927481427/2500000000) (24793042079/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22692362761/10000000000) (-10829850747/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-27041953/312500000) (-815526237/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-5469209131/2500000000) (-10397179499/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1921399808527/10000000000) (-1919225473403/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1082210541/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (300257651657/10000000000) (78689310523/2500000000) hw hr18 (by norm_num)
  have g2 := imul_nn (0) (374593109/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (300257651657/10000000000) (315131835201/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-354568169/10000000000) (0) hwi hr18 (by norm_num)
  have g4 := imul_py (-13301351249/400000000) (-318004567051/10000000000) hw hi18 (by norm_num)
  have hZI := isub (158824999441/5000000000) (13301351249/400000000) g3 g4 (by norm_num)
  have hPR2 : (9830029131/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (19179493611/5000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (286860727/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (9491699071/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9830029131/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (286860727/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (1/2) (65/128) (56739/4096) (1977215/8388608) (9830029131/5000000000) (286860727/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56739/4096) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56739/4096) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (19664238938868947673/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (19664238938868947673/2048000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (869923/262144) (871389/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3401/1024) (733/262144) (by norm_num) hx2
  have hc2r : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833943903/10000000000) := cos_encl2 _ (3401/1024) (isub (-4921988809/5000000000) (-9833943903/10000000000) (imul_py (-9838979993/10000000000) (-1229867691/1250000000) pt146.1 hd2.1 (by norm_num)) (imul_nx (-39981/80000000) (39981/80000000) pt146.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175979031/1000000000) := sin_encl2 _ (3401/1024) (iadd (-1814820283/10000000000) (-175979031/1000000000) (imul_py (-1787308791/10000000000) (-893650901/5000000000) pt146.2 hd2.1 (by norm_num)) (imul_nx (-6877873/2500000000) (6877873/2500000000) pt146.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9833943903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-175979031/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6960744969/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1383218633/2000000000) := imul_px (-6960744969/10000000000) (-1383218633/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-40102251/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-9901113/80000000) := imul_px (-40102251/312500000) (-9901113/80000000) hp2 hs2 (by norm_num)
  have hS2 : (3039255031/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (616781367/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-40102251/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-9901113/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (31167081323343506271/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (31167081323343506271/2048000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2780749/1048576) (2789811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (85/32) (4531/1048576) (by norm_num) hx3
  have hc3r : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412455247/5000000000) := cos_encl2 _ (85/32) (isub (-8865309913/10000000000) (-4412455247/5000000000) (imul_py (-8845151493/10000000000) (-4422534457/5000000000) pt147.1 hd3.1 (by norm_num)) (imul_px (-1007921/500000000) (1007921/500000000) pt147.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351667731/5000000000) := sin_encl2 _ (85/32) (iadd (4626850367/10000000000) (2351667731/5000000000) (imul_nn (4665071137/10000000000) (1166278673/2500000000) pt147.2 hd3.1 (by norm_num)) (imul_nx (-3822077/1000000000) (3822077/1000000000) pt147.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4412455247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2351667731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5118390559/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5051520031/10000000000) := imul_px (-5118390559/10000000000) (-5051520031/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1324241607/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (678868197/2500000000) := imul_nn (1324241607/5000000000) (678868197/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-259891941/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-491903299/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (682605591/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1477833663/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp102 rp103 h1 h2
  have hx4r : (39328477877764278981/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (39328477877764278981/2048000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (370645/1048576) (381995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (735/2048) (5675/1048576) (by norm_num) hx4
  have hc4r : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381893279/10000000000) := cos_encl2 _ (735/2048) (isub (2335934519/2500000000) (9381893279/10000000000) (imul_nn (1872549423/2000000000) (117036053/125000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-19009039/10000000000) (19009039/10000000000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (222687117/625000000) := sin_encl2 _ (735/2048) (iadd (692319333/2000000000) (222687117/625000000) (imul_nn (878067387/2500000000) (3512320989/10000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-50672883/10000000000) (50672883/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9381893279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (222687117/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2310771299/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2345473879/5000000000) := imul_nn (2310771299/5000000000) (2345473879/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1712153777/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1781497361/10000000000) := imul_nn (1712153777/10000000000) (1781497361/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (254240707/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1361667281/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3077364959/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (203708189/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (91317897713545462413/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (91317897713545462413/4096000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3612187/1048576) (3625445/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1767/512) (6629/1048576) (by norm_num) hx5
  have hc5r : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1901033591/2000000000) := cos_encl2 _ (1767/512) (isub (-9543878667/10000000000) (-1901033591/2000000000) (imul_py (-4762309239/5000000000) (-595276759/625000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-19260189/10000000000) (19260189/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746576061/2500000000) := sin_encl2 _ (1767/512) (iadd (-388349079/1250000000) (-746576061/2500000000) (imul_py (-3046578879/10000000000) (-3046517997/10000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-60213753/10000000000) (60213753/10000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1901033591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-746576061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-85363079/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-524715611/1250000000) := imul_px (-85363079/200000000) (-524715611/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1389400443/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-131882821/1000000000) := imul_px (-1389400443/10000000000) (-131882821/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-5392959/31250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-737195163/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (421991129/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (970251407/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp108 rp109 h1 h2
  have hx6r : (101662640524477618419/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (101662640524477618419/4096000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1565029/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12241/2048) (1819/262144) (by norm_num) hx6
  have hc6r : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388992177/2500000000) := cos_encl2 _ (12241/2048) (isub (2378478677/2500000000) (2388992177/2500000000) (imul_nn (2383706733/2500000000) (2383764121/2500000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-653507/312500000) (653507/312500000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736878943/2500000000) := sin_encl2 _ (12241/2048) (iadd (-307991459/1000000000) (-736878943/2500000000) (imul_py (-3013751459/10000000000) (-3013678903/10000000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-66163131/10000000000) (66163131/10000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388992177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736878943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3830047353/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (390120917/1000000000) := imul_nn (3830047353/10000000000) (390120917/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-31434257/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-593295469/5000000000) := imul_px (-31434257/250000000) (-593295469/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2104300473/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (606704711/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (107648559/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (188477969/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp111 rp112 h1 h2
  have hx7r : (110408995947196410081/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (110408995947196410081/4096000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (955555/524288) (963421/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (937/512) (3933/524288) (by norm_num) hx7
  have hc7r : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245641761/5000000000) := cos_encl2 _ (937/512) (isub (-2636372791/10000000000) (-1245641761/5000000000) (imul_py (-2563864227/10000000000) (-1281896043/5000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-18127141/2500000000) (18127141/2500000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (302655523/312500000) := sin_encl2 _ (937/512) (iadd (9646238589/10000000000) (302655523/312500000) (imul_nn (9665471679/10000000000) (4832871823/5000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-1923309/1000000000) (1923309/1000000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1245641761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (302655523/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-99645563/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-927409743/10000000000) := imul_px (-99645563/1000000000) (-927409743/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1795463177/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (228786157/625000000) := imul_nn (1795463177/5000000000) (228786157/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1107844843/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1499409101/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (402152059/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1103622597/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp114 rp115 h1 h2
  have hx8r : (117985433633319163839/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (117985433633319163839/4096000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1925339/524288) (1933605/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7537/2048) (4133/524288) (by norm_num) hx8
  have hc8r : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8543662253/10000000000) := cos_encl2 _ (7537/2048) (isub (-8624796723/10000000000) (-8543662253/10000000000) (imul_py (-8584362853/10000000000) (-8584096123/10000000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-4043387/1000000000) (4043387/1000000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12653429/25000000) := sin_encl2 _ (7537/2048) (iadd (-5196873273/10000000000) (-12653429/25000000) (imul_py (-5129202123/10000000000) (-20516171/40000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-1353423/200000000) (1353423/200000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8543662253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-12653429/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1524663679/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-148598177/500000000) := imul_px (-1524663679/5000000000) (-148598177/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-183737291/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-880314051/5000000000) := imul_px (-183737291/1000000000) (-880314051/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-388296503/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1472554439/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13650923/62500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1326931143/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp117 rp118 h1 h2
  have hx9r : (31167081323356669719/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (31167081323356669719/1024000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5561151/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10879/2048) (8897/1048576) (by norm_num) hx9
  have hc9r : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5713357137/10000000000) := cos_encl2 _ (10879/2048) (isub (5573061039/10000000000) (5713357137/10000000000) (imul_nn (2821553759/5000000000) (2821655329/5000000000) pt153.1 hd9.1 (by norm_num)) (imul_nx (-70046479/10000000000) (70046479/10000000000) pt153.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8207305983/10000000000) := sin_encl2 _ (10879/2048) (iadd (-8303368333/10000000000) (-8207305983/10000000000) (imul_py (-4127742871/5000000000) (-4127594287/5000000000) pt153.2 hd9.1 (by norm_num)) (imul_px (-47882591/10000000000) (47882591/10000000000) pt153.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5713357137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8207305983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (913034823/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (238056661/1250000000) := imul_nn (913034823/5000000000) (238056661/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-553558153/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-537841313/2000000000) := imul_px (-553558153/2000000000) (-537841313/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-115412869/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (431898849/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-116728617/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-35344279/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp120 rp121 h1 h2
  have hx10r : (13064637559133606829/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (13064637559133606829/409600000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (251629/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1001/2048) (4627/524288) (by norm_num) hx10
  have hc10r : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870551121/10000000000) := cos_encl2 _ (1001/2048) (isub (4393665333/5000000000) (8870551121/10000000000) (imul_nn (8828768977/10000000000) (882911281/1000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-41438311/10000000000) (41438311/10000000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773318081/10000000000) := sin_encl2 _ (1001/2048) (iadd (4617296049/10000000000) (4773318081/10000000000) (imul_nn (2347607819/5000000000) (1173849623/2500000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-77919589/10000000000) (77919589/10000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8870551121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773318081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2729255713/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (701278967/2500000000) := imul_nn (2729255713/10000000000) (701278967/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1434085287/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (301891283/2000000000) := imul_nn (1434085287/10000000000) (301891283/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (653460711/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3237014717/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (425221101/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (184264017/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (68027089941626803863/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (68027089941626803863/2048000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1887879/1048576) (1907065/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1853/1024) (9593/1048576) (by norm_num) hx11
  have hc11r : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1138063181/5000000000) := cos_encl2 _ (1853/1024) (isub (-1227003069/5000000000) (-1138063181/5000000000) (imul_py (-2365115739/10000000000) (-2365016761/10000000000) pt155.1 hd11.1 (by norm_num)) (imul_px (-88890399/10000000000) (88890399/10000000000) pt155.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737924209/10000000000) := sin_encl2 _ (1853/1024) (iadd (969424261/1000000000) (9737924209/10000000000) (imul_nn (9715880103/10000000000) (2429071679/2500000000) pt155.2 hd11.1 (by norm_num)) (imul_nx (-21637493/10000000000) (21637493/10000000000) pt155.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1138063181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9737924209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-73991099/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-673540763/10000000000) := imul_px (-73991099/1000000000) (-673540763/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1434337671/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2936095809/10000000000) := imul_nn (1434337671/5000000000) (2936095809/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (936965927/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1281736977/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (464889693/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (882041589/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp126 rp127 h1 h2
  have hx12r : (140991118402268167557/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (140991118402268167557/4096000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3151733/1048576) (3171467/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6175/2048) (9867/1048576) (by norm_num) hx12
  have hc12r : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907844083/10000000000) := cos_encl2 _ (6175/2048) (isub (-9932018669/10000000000) (-9907844083/10000000000) (imul_py (-396806039/400000000) (-9919711777/10000000000) pt156.1 hd12.1 (by norm_num)) (imul_px (-5933847/5000000000) (5933847/5000000000) pt156.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1354539433/10000000000) := sin_encl2 _ (6175/2048) (iadd (1167788247/10000000000) (1354539433/10000000000) (imul_nn (1261135921/10000000000) (1261191759/10000000000) pt156.2 hd12.1 (by norm_num)) (imul_nx (-46673837/5000000000) (46673837/5000000000) pt156.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9907844083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1354539433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2867128551/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2805157009/10000000000) := imul_px (-2867128551/10000000000) (-2805157009/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1291523/39062500) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (391022089/10000000000) := imul_nn (1291523/39062500) (391022089/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-993196697/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-48336611/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (506218429/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2400615017/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (145532661592956926661/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (145532661592956926661/4096000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2156983/524288) (2167369/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4223/1024) (5193/524288) (by norm_num) hx13
  have hc13r : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093471141/2000000000) := cos_encl2 _ (4223/1024) (isub (-2816207459/5000000000) (-1093471141/2000000000) (imul_py (-1110004287/2000000000) (-1387437297/2500000000) pt157.1 hd13.1 (by norm_num)) (imul_nx (-82393483/10000000000) (82393483/10000000000) pt157.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263108927/10000000000) := sin_encl2 _ (4223/1024) (iadd (-1674692273/2000000000) (-8263108927/10000000000) (imul_py (-8318489171/10000000000) (-8318081121/10000000000) pt157.2 hd13.1 (by norm_num)) (imul_nx (-27486097/5000000000) (27486097/5000000000) pt157.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1093471141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8263108927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1562151669/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-11611619/78125000) := imul_px (-1562151669/10000000000) (-11611619/78125000) hp13 hc13 (by norm_num)
  have hi13 : (-1161190789/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-561576471/2500000000) := imul_px (-1161190789/5000000000) (-561576471/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1277674183/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1727970287/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (863682927/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (51098483/200000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp132 rp133 h1 h2
  have hx14r : (1871718422812336281/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (1871718422812336281/51200000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2695209/524288) (2705879/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10549/2048) (5335/524288) (by norm_num) hx14
  have hc14r : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (271116099/625000000) := cos_encl2 _ (10549/2048) (isub (4153377361/10000000000) (271116099/625000000) (imul_nn (2122753783/5000000000) (4245727379/10000000000) pt158.1 hd14.1 (by norm_num)) (imul_nx (-18426041/2000000000) (18426041/2000000000) pt158.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90102663/100000000) := sin_encl2 _ (10549/2048) (iadd (-4548570793/5000000000) (-90102663/100000000) (imul_py (-2263484579/2500000000) (-905346957/1000000000) pt158.2 hd14.1 (by norm_num)) (imul_px (-4320327/1000000000) (4320327/1000000000) pt158.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (271116099/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-90102663/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1087384111/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (115934183/1000000000) := imul_nn (1087384111/10000000000) (115934183/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2431314669/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-117947631/500000000) := imul_px (-2431314669/10000000000) (-117947631/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-293592851/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-568628457/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-140789763/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19597153/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp135 rp136 h1 h2
  have hx15r : (153652060360285015269/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (153652060360285015269/4096000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6392729/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12507/2048) (10855/1048576) (by norm_num) hx15
  have hc15r : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465807459/2500000000) := cos_encl2 _ (12507/2048) (isub (614149957/625000000) (2465807459/2500000000) (imul_nn (9844550807/10000000000) (9845078341/10000000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-3630299/2000000000) (3630299/2000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651394431/10000000000) := sin_encl2 _ (12507/2048) (iadd (-927661771/5000000000) (-1651394431/10000000000) (imul_py (-438351491/2500000000) (-1753312009/10000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-50958789/5000000000) (50958789/5000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2465807459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651394431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (310506223/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2546676437/10000000000) := imul_nn (310506223/1250000000) (2546676437/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-479042751/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-417461763/10000000000) := imul_px (-479042751/10000000000) (-417461763/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1016085529/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (98902399/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-591495783/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-221490233/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp138 rp139 h1 h2
  have hx16r : (78656955755554828119/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (78656955755554828119/2048000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (741973/1048576) (764331/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1471/2048) (11179/1048576) (by norm_num) hx16
  have hc16r : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7599666283/10000000000) := cos_encl2 _ (1471/2048) (isub (7458921591/10000000000) (7599666283/10000000000) (imul_nn (3764539993/5000000000) (470594243/625000000) pt160.1 hd16.1 (by norm_num)) (imul_px (-14031679/2000000000) (14031679/2000000000) pt160.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330520647/5000000000) := sin_encl2 _ (1471/2048) (iadd (1300024251/2000000000) (3330520647/5000000000) (imul_nn (3290197141/5000000000) (6580768267/10000000000) pt160.2 hd16.1 (by norm_num)) (imul_px (-80273027/10000000000) (80273027/10000000000) pt160.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7599666283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3330520647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1824771863/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1899917477/10000000000) := imul_nn (1824771863/10000000000) (1899917477/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1590208213/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (832630559/5000000000) := imul_nn (1590208213/10000000000) (832630559/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (177553587/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3877965457/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (407216647/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (288754177/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (40188422982088076241/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (40188422982088076241/1024000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (811265/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3191/2048) (5631/524288) (by norm_num) hx17
  have hc17r : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (234299327/10000000000) := cos_encl2 _ (3191/2048) (isub (195037/100000000) (234299327/10000000000) (imul_nn (126897853/10000000000) (63452587/5000000000) pt161.1 hd17.1 (by norm_num)) (imul_px (-107394153/10000000000) (107394153/10000000000) pt161.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (250013943/250000000) := sin_encl2 _ (3191/2048) (iadd (9997255001/10000000000) (250013943/250000000) (imul_nn (9998617999/10000000000) (4999597361/5000000000) pt161.2 hd17.1 (by norm_num)) (imul_px (-681499/5000000000) (681499/5000000000) pt161.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (234299327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (250013943/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (2313393/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (3551623/625000000) := imul_nn (2313393/5000000000) (3551623/625000000) hp17 hc17 (by norm_num)
  have hi17 : (74112797/312500000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2425492967/10000000000) := imul_nn (74112797/312500000) (2425492967/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1422742089/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (157391657/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2778826151/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (967315963/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp144 rp145 h1 h2
  have hx18r : (20499600396402139317/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (820432023479080481/20480000000000000) := imul_nn (20499600396402139317/512000000000000000) (820432023479080481/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (76649/32768) (77367/32768) hx18r (by norm_num)
  have hd18 := dtrig _ (4813/2048) (359/32768) (by norm_num) hx18
  have hc18r : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6949463603/10000000000) := cos_encl2 _ (4813/2048) (isub (-7105765687/10000000000) (-6949463603/10000000000) (imul_py (-7027825533/10000000000) (-7027403757/10000000000) pt162.1 hd18.1 (by norm_num)) (imul_px (-38970077/5000000000) (38970077/5000000000) pt162.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7191042777/10000000000) := sin_encl2 _ (4813/2048) (iadd (281464991/400000000) (7191042777/10000000000) (imul_nn (7113620301/10000000000) (7114047251/10000000000) pt162.2 hd18.1 (by norm_num)) (imul_nx (-38497763/5000000000) (38497763/5000000000) pt162.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6949463603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7191042777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-837422997/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1601429979/10000000000) := imul_px (-837422997/5000000000) (-1601429979/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (101344709/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1694946009/10000000000) := imul_nn (101344709/625000000) (1694946009/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (146329773/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1166680723/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (880068299/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5564209861/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp164 rp165 h1 h2
  have hx19r : (167064523238871247761/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2089447510591620809/51200000000000000) := imul_nn (167064523238871247761/4096000000000000000) (2089447510591620809/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1618909/524288) (1630755/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6347/2048) (5923/524288) (by norm_num) hx19
  have hc19r : (-1999155771/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-249638699/250000000) := cos_encl2 _ (6347/2048) (isub (-1999155771/2000000000) (-249638699/250000000) (imul_py (-9990982189/10000000000) (-4995172313/5000000000) pt163.1 hd19.1 (by norm_num)) (imul_px (-2398333/5000000000) (2398333/5000000000) pt163.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (77922611/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (134364577/2500000000) := sin_encl2 _ (6347/2048) (iadd (77922611/2500000000) (134364577/2500000000) (imul_nn (106140207/2500000000) (106146981/2500000000) pt163.2 hd19.1 (by norm_num)) (imul_nx (-7054399/625000000) (7054399/625000000) pt163.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1999155771/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-249638699/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (77922611/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (134364577/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1146595269/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-13992153/62500000) := imul_px (-1146595269/5000000000) (-13992153/62500000) hp19 hc19 (by norm_num)
  have hi19 : (69880517/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (61650739/5000000000) := imul_nn (69880517/10000000000) (61650739/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-561276177/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (47308483/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1117555503/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5687511339/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-47308483/10000000000) (561276177/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (15480708419/2500000000) (7882812957/1000000000) hT hI19 (by norm_num)
  have e3 := icmul (-21785310111/5000000000) (-265850907/62500000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (18304904971/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (36853260627/10000000000) := iadd (18304904971/10000000000) (36853260627/10000000000) (iadd (61875525193/10000000000) (79389405747/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15558422153/10000000000) (1311378213/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-284375567/1000000000) (-550046849/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (1327729823/10000000000) (1171364041/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-15700962839/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (141370203/500000000) := isub (-15700962839/10000000000) (141370203/500000000) (isub (-13358234757/10000000000) (4155133883/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (17216907/156250000) (1146595269/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (96800553/1000000000) (427235407/2500000000) hT hi19 (by norm_num)
  have hY := iadd (1034943789/5000000000) (2855536897/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6356661467/2000000000) (-31011748791/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-61650739/10000000000) (-8598579/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-31748913019/10000000000) (-7737524513/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-7693988657/40000000) (-960660841763/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1082801819/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (430134831329/10000000000) (441094549693/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (26702213/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (430134831329/10000000000) (220560625953/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-248307089/5000000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-23717004329/10000000000) (-1678286907/1250000000) hw hi19 (by norm_num)
  have hZI := isub (6464840539/5000000000) (23717004329/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18763692799/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (37753059171/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-84602343/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (18805882519/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18763692799/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (28385/2048) (15035/65536) (18763692799/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp166 rp167 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt95.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt95.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt95.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt95.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1732386977/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6885615561/10000000000) := imul_px (-1732386977/2500000000) (-6885615561/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1238310889/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-74675923/625000000) := imul_px (-1238310889/10000000000) (-74675923/625000000) hp2 hs2 (by norm_num)
  have hS2 : (767613023/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3114384439/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1238310889/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-74675923/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp168 rp169 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt98.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt98.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt98.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt98.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2526263737/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-623247609/1250000000) := imul_px (-2526263737/5000000000) (-623247609/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2667449233/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2734176761/10000000000) := imul_nn (2667449233/10000000000) (2734176761/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-991037691/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1871596433/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (178642293/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1539361993/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp170 rp171 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt101.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt101.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt101.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt101.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4589541319/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4657583129/10000000000) := imul_nn (4589541319/10000000000) (4657583129/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (205869113/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (857211239/5000000000) := imul_nn (205869113/1250000000) (857211239/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2607465937/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (348248337/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (192255703/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3253784471/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp172 rp173 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4230573709/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-83230771/200000000) := imul_px (-4230573709/10000000000) (-83230771/200000000) hp5 hc5 (by norm_num)
  have hi5 : (-264116673/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-625779301/5000000000) := imul_px (-264116673/2000000000) (-625779301/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-405776943/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-687775927/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1755507883/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2002225869/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp174 rp175 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt107.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt107.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt107.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt107.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (470034543/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1915543297/5000000000) := imul_nn (470034543/1250000000) (1915543297/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-129053307/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-243950431/2000000000) := imul_px (-129053307/1000000000) (-243950431/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (534292143/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (122776737/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (464974813/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (391236857/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp176 rp177 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt110.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt110.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt110.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt110.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-464498887/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-861028207/10000000000) := imul_px (-464498887/5000000000) (-861028207/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3550455891/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (36186187/100000000) := imul_nn (3550455891/10000000000) (36186187/100000000) hp7 hs7 (by norm_num)
  have hS7 : (604085399/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1594506533/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (250964419/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2200546207/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp178 rp179 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt113.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt113.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt113.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt113.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1513764043/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2951309593/10000000000) := imul_px (-1513764043/5000000000) (-2951309593/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1761446647/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-421397733/2500000000) := imul_px (-1761446647/10000000000) (-421397733/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-227419661/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-67840153/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2253984057/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1357750741/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp180 rp181 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt116.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt116.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt116.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt116.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1750423381/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (913531261/5000000000) := imul_nn (1750423381/10000000000) (913531261/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2750575379/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-41776107/156250000) := imul_px (-2750575379/10000000000) (-41776107/156250000) hp9 hs9 (by norm_num)
  have hS9 : (-68933907/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (235129731/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-248295661/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (20915317/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp182 rp183 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt119.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt119.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt119.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt119.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1352457351/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (694846631/2500000000) := imul_nn (1352457351/5000000000) (694846631/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (340433353/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (71801497/500000000) := imul_nn (340433353/2500000000) (71801497/500000000) hp10 hs10 (by norm_num)
  have hS10 : (527196159/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1624822993/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (86514209/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (738930287/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp184 rp185 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt122.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt122.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt122.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt122.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-84308543/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-152403333/2500000000) := imul_px (-84308543/1250000000) (-152403333/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2827797027/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1446677449/5000000000) := imul_nn (2827797027/10000000000) (1446677449/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1961512451/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1320016327/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3692939117/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (273200967/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp186 rp187 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt125.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt125.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt125.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt125.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2805295531/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1371731277/5000000000) := imul_px (-2805295531/10000000000) (-1371731277/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (94019367/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (437514923/10000000000) := imul_nn (94019367/2500000000) (437514923/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-21094577/250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-1034299/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (813803317/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (961746079/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp188 rp189 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt128.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt128.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt128.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt128.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1573621953/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-374763721/2500000000) := imul_px (-1573621953/10000000000) (-374763721/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2247566493/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2172790321/10000000000) := imul_px (-2247566493/10000000000) (-2172790321/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2417405033/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-100155299/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (455362523/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1317970037/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp190 rp191 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt131.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt131.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt131.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt131.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (6363571/62500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (544170553/5000000000) := imul_nn (6363571/62500000) (544170553/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2403039997/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2332572289/10000000000) := imul_px (-2403039997/10000000000) (-2332572289/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1399233673/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-257071839/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-116317981/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (60673557/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp192 rp193 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt134.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (7569107/31250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (496856789/2000000000) := imul_nn (7569107/31250000) (496856789/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-16246501/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-733861/16000000) := imul_px (-16246501/312500000) (-733861/16000000) hp15 hs15 (by norm_num)
  have hS15 : (1022880567/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1970140267/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1101477937/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-7764767/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp194 rp195 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39328477877803428891/1024000000000000000) := imul_nn (19653495157590031517/512000000000000000) (39328477877803428891/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719969/1048576) (742303/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (357/512) (11167/1048576) (by norm_num) hx16
  have hc16r : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (241699773/312500000) := cos_encl2 _ (357/512) (isub (474824357/625000000) (241699773/312500000) (imul_nn (3832786931/5000000000) (3833004293/5000000000) pt137.1 hd16.1 (by norm_num)) (imul_px (-1367683/200000000) (1367683/200000000) pt137.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502879709/10000000000) := sin_encl2 _ (357/512) (iadd (6339234479/10000000000) (6502879709/10000000000) (imul_nn (3210437513/5000000000) (3210619581/5000000000) pt137.2 hd16.1 (by norm_num)) (imul_px (-81640547/10000000000) (81640547/10000000000) pt137.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (241699773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6502879709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1818772419/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (236520777/1250000000) := imul_nn (1818772419/10000000000) (236520777/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (60704683/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (397721247/2500000000) := imul_nn (60704683/400000000) (397721247/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1420826493/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3862306483/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (208069569/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (89724353/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp196 rp197 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160753691928456421029/4096000000000000000) := imul_nn (10041616394667911963/256000000000000000) (160753691928456421029/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (799979/524288) (811285/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3147/2048) (5653/524288) (by norm_num) hx17
  have hc17r : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449445269/10000000000) := cos_encl2 _ (3147/2048) (isub (29238311/1250000000) (449445269/10000000000) (imul_nn (341665947/10000000000) (34168581/1000000000) pt140.1 hd17.1 (by norm_num)) (imul_px (-107759459/10000000000) (107759459/10000000000) pt140.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (624865311/625000000) := sin_encl2 _ (3147/2048) (iadd (39959583/40000000) (624865311/625000000) (imul_nn (999357989/1000000000) (2498540209/2500000000) pt140.2 hd17.1 (by norm_num)) (imul_px (-184207/500000000) (184207/500000000) pt140.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (449445269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (624865311/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (10854797/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (106620269/10000000000) := imul_nn (10854797/2000000000) (106620269/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2317983837/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1185876221/5000000000) := imul_nn (2317983837/10000000000) (1185876221/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2895926971/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (124028961/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (109364919/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (380734209/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp198 rp199 h1 h2
  have hx18r : (5122100051460073831/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8199840158566064367/204800000000000000) := imul_nn (5122100051460073831/128000000000000000) (8199840158566064367/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1214813/524288) (1226403/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (5795/524288) (by norm_num) hx18
  have hc18r : (-3475073513/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6789087637/10000000000) := cos_encl2 _ (149/64) (isub (-3475073513/5000000000) (-6789087637/10000000000) (imul_py (-1373965431/2000000000) (-1717351877/2500000000) pt143.1 hd18.1 (by norm_num)) (imul_px (-80319871/10000000000) (80319871/10000000000) pt143.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (898795111/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7342670353/10000000000) := sin_encl2 _ (149/64) (iadd (898795111/1250000000) (7342670353/10000000000) (imul_nn (3633146837/5000000000) (7266737567/10000000000) pt143.2 hd18.1 (by norm_num)) (imul_nx (-37966393/5000000000) (37966393/5000000000) pt143.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3475073513/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6789087637/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (898795111/1250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7342670353/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1601589539/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-764770739/5000000000) := imul_px (-1601589539/10000000000) (-764770739/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1619945979/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (846021241/5000000000) := imul_nn (1619945979/10000000000) (846021241/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (161792179/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1219692637/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2177034477/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1374846143/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-60031747/500000000) (-626944693/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (30140447051/5000000000) (76179096981/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-14414305851/5000000000) (-6882936651/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1512582373/500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (12005101421/2500000000) := iadd (1512582373/500000000) (12005101421/2500000000) (iadd (29540129581/5000000000) (2361004759/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (716789913/400000000) (8447771061/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-541345669/2000000000) (-2109002149/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (14579513811/5000000000) (7614191169/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-5214007351/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (7338784967/10000000000) := isub (-5214007351/5000000000) (7338784967/10000000000) (isub (10014374987/5000000000) (36497812589/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (740871653/10000000000) (49267647/625000000) hM hr18 (by norm_num)
  have u2 := imul_nn (179421673/80000000) (11719335741/5000000000) hT hi18 (by norm_num)
  have hY := iadd (11584290389/5000000000) (12113476917/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22185690639/10000000000) (-2647010441/1250000000) hT hr18 (by norm_num)
  have v2 := imul_py (-10410027/125000000) (-784661333/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-10700514653/5000000000) (-2542910171/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-120087411739/625000000) (-1919224252699/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86529541/400000000) (1082210541/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (36694163751/1250000000) (307729187851/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (70086591/2000000000) (183114621/2500000000) hwi hi18 (by norm_num)
  have hZ := iadd (293903742963/10000000000) (61692329267/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-693302833/10000000000) (-66175261/2000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-162554401773/5000000000) (-62180792219/2000000000) hw hi18 (by norm_num)
  have hZI := isub (155105329131/5000000000) (324777927241/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19498836019/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (37864178473/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (294946609/2500000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (1221431321/625000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19498836019/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (294946609/2500000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (65/128) (33/64) (56739/4096) (483267/2097152) (19498836019/10000000000) (294946609/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

end RB2_G4x_c34
end EM

#print axioms EM.RB2_G4x_c34.tile0
#print axioms EM.RB2_G4x_c34.tile1
#print axioms EM.RB2_G4x_c34.tile2
#print axioms EM.RB2_G4x_c34.tile3
#print axioms EM.RB2_G4x_c34.tile4
#print axioms EM.RB2_G4x_c34.tile5
