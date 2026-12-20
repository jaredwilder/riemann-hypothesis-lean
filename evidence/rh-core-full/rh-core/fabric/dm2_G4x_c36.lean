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
namespace RB2_G4x_c36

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

theorem pt0 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4403061557/5000000000) ≤ Real.cos (5423/2048) ∧ Real.cos (5423/2048) ≤ (-8806123113/10000000000)) ∧ ((1184593699/2500000000) ≤ Real.sin (5423/2048) ∧ Real.sin (5423/2048) ≤ (4738374797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9398406403/10000000000) ≤ Real.cos (357/1024) ∧ Real.cos (357/1024) ≤ (2349601601/2500000000)) ∧ ((3416131887/10000000000) ≤ Real.sin (357/1024) ∧ Real.sin (357/1024) ≤ (213508243/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9561097607/10000000000) ≤ Real.cos (7043/2048) ∧ Real.cos (7043/2048) ≤ (-4780548803/5000000000)) ∧ ((-1465043733/5000000000) ≤ Real.sin (7043/2048) ∧ Real.sin (7043/2048) ≤ (-586017493/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9494496941/10000000000) ≤ Real.cos (6107/1024) ∧ Real.cos (6107/1024) ≤ (4747248471/5000000000)) ∧ ((-1569596113/5000000000) ≤ Real.sin (6107/1024) ∧ Real.sin (6107/1024) ≤ (-125567689/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8663455501/10000000000) ≤ Real.cos (7505/2048) ∧ Real.cos (7505/2048) ≤ (-17326911/20000000)) ∧ ((-4994450801/10000000000) ≤ Real.sin (7505/2048) ∧ Real.sin (7505/2048) ≤ (-12486127/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1094600467/5000000000) ≤ Real.cos (3669/2048) ∧ Real.cos (3669/2048) ≤ (-2189200933/10000000000)) ∧ ((4878713951/5000000000) ≤ Real.sin (3669/2048) ∧ Real.sin (3669/2048) ≤ (9757427903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2853707153/5000000000) ≤ Real.cos (8407/2048) ∧ Real.cos (8407/2048) ≤ (-1141482861/2000000000)) ∧ ((-8211298433/10000000000) ≤ Real.sin (8407/2048) ∧ Real.sin (8407/2048) ≤ (-64150769/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1533201717/2000000000) ≤ Real.cos (357/512) ∧ Real.cos (357/512) ≤ (3833004293/5000000000)) ∧ ((6421239161/10000000000) ≤ Real.sin (357/512) ∧ Real.sin (357/512) ≤ (3210619581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((341685809/10000000000) ≤ Real.cos (3147/2048) ∧ Real.cos (3147/2048) ≤ (34168581/1000000000)) ∧ ((1998832167/2000000000) ≤ Real.sin (3147/2048) ∧ Real.sin (3147/2048) ≤ (2498540209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9838979993/10000000000) ≤ Real.cos (3401/1024) ∧ Real.cos (3401/1024) ≤ (-1229872499/1250000000)) ∧ ((-1787308791/10000000000) ≤ Real.sin (3401/1024) ∧ Real.sin (3401/1024) ≤ (-178730879/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-8845151493/10000000000) ≤ Real.cos (85/32) ∧ Real.cos (85/32) ≤ (-2211287873/2500000000)) ∧ ((4665114691/10000000000) ≤ Real.sin (85/32) ∧ Real.sin (85/32) ≤ (1166278673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((9362884239/10000000000) ≤ Real.cos (735/2048) ∧ Real.cos (735/2048) ≤ (117036053/125000000)) ∧ ((878080247/2500000000) ≤ Real.sin (735/2048) ∧ Real.sin (735/2048) ≤ (3512320989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-4762309239/5000000000) ≤ Real.cos (1767/512) ∧ Real.cos (1767/512) ≤ (-9524618477/10000000000)) ∧ ((-3046578879/10000000000) ≤ Real.sin (1767/512) ∧ Real.sin (1767/512) ≤ (-1523289439/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((9535056483/10000000000) ≤ Real.cos (12241/2048) ∧ Real.cos (12241/2048) ≤ (2383764121/2500000000)) ∧ ((-3013751459/10000000000) ≤ Real.sin (12241/2048) ∧ Real.sin (12241/2048) ≤ (-1506875729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-2563864227/10000000000) ≤ Real.cos (937/512) ∧ Real.cos (937/512) ≤ (-1281932113/5000000000)) ∧ ((1933148729/2000000000) ≤ Real.sin (937/512) ∧ Real.sin (937/512) ≤ (4832871823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-8584362853/10000000000) ≤ Real.cos (7537/2048) ∧ Real.cos (7537/2048) ≤ (-2146090713/2500000000)) ∧ ((-5129202123/10000000000) ≤ Real.sin (7537/2048) ∧ Real.sin (7537/2048) ≤ (-2564601061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((5643310657/10000000000) ≤ Real.cos (10879/2048) ∧ Real.cos (10879/2048) ≤ (2821655329/5000000000)) ∧ ((-4127742871/5000000000) ≤ Real.sin (10879/2048) ∧ Real.sin (10879/2048) ≤ (-8255485741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((8829112809/10000000000) ≤ Real.cos (1001/2048) ∧ Real.cos (1001/2048) ≤ (882911281/1000000000)) ∧ ((4695398491/10000000000) ≤ Real.sin (1001/2048) ∧ Real.sin (1001/2048) ≤ (1173849623/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-2365115739/10000000000) ≤ Real.cos (1853/1024) ∧ Real.cos (1853/1024) ≤ (-1182557869/5000000000)) ∧ ((1943257343/2000000000) ≤ Real.sin (1853/1024) ∧ Real.sin (1853/1024) ≤ (2429071679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-396806039/400000000) ≤ Real.cos (6175/2048) ∧ Real.cos (6175/2048) ≤ (-4960075487/5000000000)) ∧ ((630595879/5000000000) ≤ Real.sin (6175/2048) ∧ Real.sin (6175/2048) ≤ (1261191759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((2122863689/5000000000) ≤ Real.cos (10549/2048) ∧ Real.cos (10549/2048) ≤ (4245727379/10000000000)) ∧ ((-2263484579/2500000000) ≤ Real.sin (10549/2048) ∧ Real.sin (10549/2048) ≤ (-1810787663/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((492253917/500000000) ≤ Real.cos (12507/2048) ∧ Real.cos (12507/2048) ≤ (9845078341/10000000000)) ∧ ((-438351491/2500000000) ≤ Real.sin (12507/2048) ∧ Real.sin (12507/2048) ≤ (-1753405963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((7529507887/10000000000) ≤ Real.cos (1471/2048) ∧ Real.cos (1471/2048) ≤ (470594243/625000000)) ∧ ((3290384133/5000000000) ≤ Real.sin (1471/2048) ∧ Real.sin (1471/2048) ≤ (6580768267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((126905173/10000000000) ≤ Real.cos (3191/2048) ∧ Real.cos (3191/2048) ≤ (63452587/5000000000)) ∧ ((9999194721/10000000000) ≤ Real.sin (3191/2048) ∧ Real.sin (3191/2048) ≤ (4999597361/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-7027825533/10000000000) ≤ Real.cos (4813/2048) ∧ Real.cos (4813/2048) ≤ (-1756956383/2500000000)) ∧ ((28456189/40000000) ≤ Real.sin (4813/2048) ∧ Real.sin (4813/2048) ≤ (7114047251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-4441785209/5000000000) ≤ Real.cos (5457/2048) ∧ Real.cos (5457/2048) ≤ (-8883570417/10000000000)) ∧ ((4591533147/10000000000) ≤ Real.sin (5457/2048) ∧ Real.sin (5457/2048) ≤ (1147883287/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((4662307373/5000000000) ≤ Real.cos (757/2048) ∧ Real.cos (757/2048) ≤ (9324614747/10000000000)) ∧ ((1806347131/5000000000) ≤ Real.sin (757/2048) ∧ Real.sin (757/2048) ≤ (3612694263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-4744131601/5000000000) ≤ Real.cos (1773/512) ∧ Real.cos (1773/512) ≤ (-9488263201/10000000000)) ∧ ((-1578991879/5000000000) ≤ Real.sin (1773/512) ∧ Real.sin (1773/512) ≤ (-3157983757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((95753677/100000000) ≤ Real.cos (12269/2048) ∧ Real.cos (12269/2048) ≤ (9575367701/10000000000)) ∧ ((-1441555879/5000000000) ≤ Real.sin (12269/2048) ∧ Real.sin (12269/2048) ≤ (-2883111757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-1062896807/1250000000) ≤ Real.cos (7569/2048) ∧ Real.cos (7569/2048) ≤ (-1700634891/2000000000)) ∧ ((-210508049/400000000) ≤ Real.sin (7569/2048) ∧ Real.sin (7569/2048) ≤ (-657837653/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((288979033/500000000) ≤ Real.cos (10913/2048) ∧ Real.cos (10913/2048) ≤ (5779580661/10000000000)) ∧ ((-4080332321/5000000000) ≤ Real.sin (10913/2048) ∧ Real.sin (10913/2048) ≤ (-8160664641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((8745216737/10000000000) ≤ Real.cos (1037/2048) ∧ Real.cos (1037/2048) ≤ (4372608369/5000000000)) ∧ ((4849864349/10000000000) ≤ Real.sin (1037/2048) ∧ Real.sin (1037/2048) ≤ (96997287/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-9942367717/10000000000) ≤ Real.cos (3107/1024) ∧ Real.cos (3107/1024) ≤ (-2485591929/2500000000)) ∧ ((536032691/5000000000) ≤ Real.sin (3107/1024) ∧ Real.sin (3107/1024) ≤ (1072065383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-1346625681/2500000000) ≤ Real.cos (4243/1024) ∧ Real.cos (4243/1024) ≤ (-5386502723/10000000000)) ∧ ((-52658091/62500000) ≤ Real.sin (4243/1024) ∧ Real.sin (4243/1024) ≤ (-8425294559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((9878964139/10000000000) ≤ Real.cos (12549/2048) ∧ Real.cos (12549/2048) ≤ (493948207/500000000)) ∧ ((-1551150393/10000000000) ≤ Real.sin (12549/2048) ∧ Real.sin (12549/2048) ≤ (-193893799/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((7389688033/10000000000) ≤ Real.cos (757/1024) ∧ Real.cos (757/1024) ≤ (3694844017/5000000000)) ∧ ((3368698219/5000000000) ≤ Real.sin (757/1024) ∧ Real.sin (757/1024) ≤ (6737396439/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-87934037/10000000000) ≤ Real.cos (3235/2048) ∧ Real.cos (3235/2048) ≤ (-21983509/2500000000)) ∧ ((2499903343/2500000000) ≤ Real.sin (3235/2048) ∧ Real.sin (3235/2048) ≤ (9999613373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-7182431029/10000000000) ≤ Real.cos (2429/1024) ∧ Real.cos (2429/1024) ≤ (-1795607757/2500000000)) ∧ ((6957922427/10000000000) ≤ Real.sin (2429/1024) ∧ Real.sin (2429/1024) ≤ (1739480607/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-4998998971/5000000000) ≤ Real.cos (6393/2048) ∧ Real.cos (6393/2048) ≤ (-9997997941/10000000000)) ∧ ((200092869/10000000000) ≤ Real.sin (6393/2048) ∧ Real.sin (6393/2048) ≤ (20009287/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((4806944557/5000000000) ≤ Real.cos (12297/2048) ∧ Real.cos (12297/2048) ≤ (1922777823/2000000000)) ∧ ((-550386631/2000000000) ≤ Real.sin (12297/2048) ∧ Real.sin (12297/2048) ≤ (-1375966577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-2845899591/10000000000) ≤ Real.cos (119/64) ∧ Real.cos (119/64) ≤ (-284589959/1000000000)) ∧ ((958649339/1000000000) ≤ Real.sin (119/64) ∧ Real.sin (119/64) ≤ (9586493391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-2104977533/2500000000) ≤ Real.cos (7601/2048) ∧ Real.cos (7601/2048) ≤ (-8419910131/10000000000)) ∧ ((-5394915513/10000000000) ≤ Real.sin (7601/2048) ∧ Real.sin (7601/2048) ≤ (-674364439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((5914257779/10000000000) ≤ Real.cos (10947/2048) ∧ Real.cos (10947/2048) ≤ (295712889/500000000)) ∧ ((-8063594417/10000000000) ≤ Real.sin (10947/2048) ∧ Real.sin (10947/2048) ≤ (-503974651/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((4329309273/5000000000) ≤ Real.cos (1073/2048) ∧ Real.cos (1073/2048) ≤ (8658618547/10000000000)) ∧ ((1250707921/2500000000) ≤ Real.sin (1073/2048) ∧ Real.sin (1073/2048) ≤ (1000566337/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-2714572361/10000000000) ≤ Real.cos (945/512) ∧ Real.cos (945/512) ≤ (-67864309/250000000)) ∧ ((9624505021/10000000000) ≤ Real.sin (945/512) ∧ Real.sin (945/512) ≤ (4812252511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((-4980273501/5000000000) ≤ Real.cos (1563/512) ∧ Real.cos (1563/512) ≤ (-9960547001/10000000000)) ∧ ((887413903/10000000000) ≤ Real.sin (1563/512) ∧ Real.sin (1563/512) ≤ (55463369/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-522092929/1000000000) ≤ Real.cos (4263/1024) ∧ Real.cos (4263/1024) ≤ (-5220929289/10000000000)) ∧ ((-1066110757/1250000000) ≤ Real.sin (4263/1024) ∧ Real.sin (4263/1024) ≤ (-1705777211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((920947793/2000000000) ≤ Real.cos (10631/2048) ∧ Real.cos (10631/2048) ≤ (2302369483/5000000000)) ∧ ((-1775346491/2000000000) ≤ Real.sin (10631/2048) ∧ Real.sin (10631/2048) ≤ (-4438366227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((9908695283/10000000000) ≤ Real.cos (12591/2048) ∧ Real.cos (12591/2048) ≤ (2477173821/2500000000)) ∧ ((-337060619/2500000000) ≤ Real.sin (12591/2048) ∧ Real.sin (12591/2048) ≤ (-53929699/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-15136633/500000000) ≤ Real.cos (3279/2048) ∧ Real.cos (3279/2048) ≤ (-302732659/10000000000)) ∧ ((2498854149/2500000000) ≤ Real.sin (3279/2048) ∧ Real.sin (3279/2048) ≤ (9995416597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-499998499/500000000) ≤ Real.cos (6439/2048) ∧ Real.cos (6439/2048) ≤ (-9999969979/10000000000)) ∧ ((-3062891/1250000000) ≤ Real.sin (6439/2048) ∧ Real.sin (6439/2048) ≤ (-24503127/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1723031173/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3424214461/5000000000) := imul_px (-1723031173/2500000000) (-3424214461/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1231623357/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1188362019/10000000000) := imul_px (-1231623357/10000000000) (-1188362019/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (776968827/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1575785539/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1231623357/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1188362019/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5009347499/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2471684949/5000000000) := imul_px (-5009347499/10000000000) (-2471684949/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1322326397/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (542161981/2000000000) := imul_nn (1322326397/5000000000) (542161981/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1901472191/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-89589941/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1413029437/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (761223943/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (227005133/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (575926437/1250000000) := imul_nn (227005133/500000000) (575926437/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (407302971/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (211994333/1250000000) := imul_nn (407302971/2500000000) (211994333/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2638630469/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (703903169/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3042241321/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (64368051/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-835542493/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4109539993/10000000000) := imul_px (-835542493/2000000000) (-4109539993/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-260816521/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1235920337/10000000000) := imul_px (-260816521/2000000000) (-1235920337/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-384770499/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1293927317/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (434539679/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1982482213/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (927001477/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3777832491/10000000000) := imul_nn (927001477/2500000000) (3777832491/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1272593987/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-601398379/5000000000) := imul_px (-1272593987/10000000000) (-601398379/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (271115489/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1241952587/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (465564729/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (155937091/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-914981567/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-424018691/5000000000) := imul_px (-914981567/10000000000) (-424018691/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (874222033/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3564022971/10000000000) := imul_nn (874222033/2500000000) (3564022971/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (250788469/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (102241737/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3962452861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2171854213/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2978741593/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2903751033/10000000000) := imul_px (-2978741593/10000000000) (-2903751033/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1733062169/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1658428659/10000000000) := imul_px (-1733062169/10000000000) (-1658428659/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-107799953/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1267883241/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (557347673/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2685279767/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (172063227/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (897983597/5000000000) := imul_nn (172063227/1000000000) (897983597/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2703762507/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1314083321/5000000000) := imul_px (-2703762507/10000000000) (-1314083321/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-2083489/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (528083953/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-94874363/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (91381/16000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2656691233/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (109193421/400000000) := imul_nn (2656691233/10000000000) (109193421/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1337456303/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (352607087/2500000000) := imul_nn (1337456303/10000000000) (352607087/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (530504851/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1628959739/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (107885561/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1467541473/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-132390171/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-74787419/1250000000) := imul_px (-132390171/2000000000) (-74787419/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2775315171/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (88739281/312500000) := imul_nn (2775315171/10000000000) (88739281/312500000) hp11 hs11 (by norm_num)
  have hS11 : (9952867/50000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1329810063/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3638399659/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (861439693/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2751360623/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2690716501/10000000000) := imul_px (-2751360623/10000000000) (-2690716501/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (36884697/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (85820643/2000000000) := imul_nn (36884697/1000000000) (85820643/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-760787223/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-248771/80000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4007246629/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (59203771/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1542402419/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-367328741/2500000000) := imul_px (-1542402419/10000000000) (-367328741/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2202976383/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2129684087/10000000000) := imul_px (-2202976383/10000000000) (-2129684087/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1151594821/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1500411339/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (902135123/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2606617593/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (31168559/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (213226401/2000000000) := imul_nn (31168559/312500000) (213226401/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-588500663/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2284972291/10000000000) := imul_px (-588500663/2500000000) (-2284972291/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-652897877/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-217139667/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-274866203/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (160822651/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (47428171/200000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2432277229/10000000000) := imul_nn (47428171/200000000) (2432277229/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-254502273/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-449061253/10000000000) := imul_px (-254502273/5000000000) (-449061253/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (266403199/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (399599579/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-132342119/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-127415951/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39328477877803428891/1024000000000000000) := imul_nn (19653495157590031517/512000000000000000) (39328477877803428891/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719969/1048576) (742303/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (357/512) (11167/1048576) (by norm_num) hx16
  have hc16r : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (241699773/312500000) := cos_encl2 _ (357/512) (isub (474824357/625000000) (241699773/312500000) (imul_nn (3832786931/5000000000) (3833004293/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1367683/200000000) (1367683/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502879709/10000000000) := sin_encl2 _ (357/512) (iadd (6339234479/10000000000) (6502879709/10000000000) (imul_nn (3210437513/5000000000) (3210619581/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-81640547/10000000000) (81640547/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (241699773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6502879709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (355959959/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1851621223/10000000000) := imul_nn (355959959/2000000000) (1851621223/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1485097603/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (778397897/5000000000) := imul_nn (1485097603/10000000000) (778397897/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2845412591/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1924809559/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (426360651/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1429379843/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160753691928456421029/4096000000000000000) := imul_nn (10041616394667911963/256000000000000000) (160753691928456421029/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (799979/524288) (811285/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3147/2048) (5653/524288) (by norm_num) hx17
  have hc17r : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449445269/10000000000) := cos_encl2 _ (3147/2048) (isub (29238311/1250000000) (449445269/10000000000) (imul_nn (341665947/10000000000) (34168581/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-107759459/10000000000) (107759459/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (624865311/625000000) := sin_encl2 _ (3147/2048) (iadd (39959583/40000000) (624865311/625000000) (imul_nn (999357989/1000000000) (2498540209/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-184207/500000000) (184207/500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (449445269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (624865311/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (10617171/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (20857239/2000000000) := imul_nn (10617171/2000000000) (20857239/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2267240083/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2319831299/10000000000) := imul_nn (2267240083/10000000000) (2319831299/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1449249223/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3953905313/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1346800367/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1874605571/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-957586443/5000000000) (-276263133/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (3729216563/1000000000) (1622974327/312500000) hT hI17 (by norm_num)
  have e3 := icmul (180491907/2000000000) (354573063/2000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (36279452279/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (26163364057/5000000000) := iadd (36279452279/10000000000) (26163364057/5000000000) (iadd (4422124093/1250000000) (50553862799/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20064459213/5000000000) (54770662489/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1816024147/10000000000) (-1283669099/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (38543081411/10000000000) (39437132083/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (987727721/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (721744209/400000000) := isub (987727721/5000000000) (721744209/400000000) (isub (1656503501/400000000) (14146671659/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25256813/5000000000) (-25298727/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (31389319/10000000) (32134987323/10000000000) hT hi17 (by norm_num)
  have hY := iadd (15669402687/5000000000) (8027422149/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (367479573/5000000000) (144460313/1000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-561834143/5000000000) (-540240801/5000000000) hM hi17 (by norm_num)
  have hYI := isub (453860187/2500000000) (321033927/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-960698073209/5000000000) (-1919221811293/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86529541/200000000) (1298652649/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-500937733/250000000) (-5094176539/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (490458109/5000000000) (1506327531/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-9528296551/5000000000) (-8682025547/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (22967473/10000000000) (16928943/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-27858218239/625000000) (-435133661873/10000000000) hw hi17 (by norm_num)
  have hZI := isub (217578314673/5000000000) (111449801899/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5032798327/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (36614766479/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1412220233/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (3864235017/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5032798327/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1412220233/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (33/64) (67/128) (56739/4096) (1946435/8388608) (5032798327/2500000000) (1412220233/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56739/4096) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56739/4096) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19664238938868947673/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (19664238938868947673/2048000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (869923/262144) (871389/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3401/1024) (733/262144) (by norm_num) hx2
  have hc2r : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833943903/10000000000) := cos_encl2 _ (3401/1024) (isub (-4921988809/5000000000) (-9833943903/10000000000) (imul_py (-9838979993/10000000000) (-1229867691/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-39981/80000000) (39981/80000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175979031/1000000000) := sin_encl2 _ (3401/1024) (iadd (-1814820283/10000000000) (-175979031/1000000000) (imul_py (-1787308791/10000000000) (-893650901/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-6877873/2500000000) (6877873/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9833943903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-175979031/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-688576401/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-273663723/400000000) := imul_px (-688576401/1000000000) (-273663723/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-63472433/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-153038411/1250000000) := imul_px (-63472433/500000000) (-153038411/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (311423599/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (126336277/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-63472433/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-153038411/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31167081323343506271/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (31167081323343506271/2048000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2780749/1048576) (2789811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (85/32) (4531/1048576) (by norm_num) hx3
  have hc3r : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412455247/5000000000) := cos_encl2 _ (85/32) (isub (-8865309913/10000000000) (-4412455247/5000000000) (imul_py (-8845151493/10000000000) (-4422534457/5000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-1007921/500000000) (1007921/500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351667731/5000000000) := sin_encl2 _ (85/32) (iadd (4626850367/10000000000) (2351667731/5000000000) (imul_nn (4665071137/10000000000) (1166278673/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-3822077/1000000000) (3822077/1000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4412455247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2351667731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5031278927/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4965546511/10000000000) := imul_px (-5031278927/10000000000) (-4965546511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1301703893/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (166828577/625000000) := imul_nn (1301703893/5000000000) (166828577/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1917042937/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-903569793/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (666979563/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (180618743/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39328477877764278981/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (39328477877764278981/2048000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (370645/1048576) (381995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (735/2048) (5675/1048576) (by norm_num) hx4
  have hc4r : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381893279/10000000000) := cos_encl2 _ (735/2048) (isub (2335934519/2500000000) (9381893279/10000000000) (imul_nn (1872549423/2000000000) (117036053/125000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-19009039/10000000000) (19009039/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (222687117/625000000) := sin_encl2 _ (735/2048) (iadd (692319333/2000000000) (222687117/625000000) (imul_nn (878067387/2500000000) (3512320989/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50672883/10000000000) (50672883/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9381893279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (222687117/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (565314007/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (918086153/2000000000) := imul_nn (565314007/1250000000) (918086153/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1675465699/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1743323677/10000000000) := imul_nn (1675465699/10000000000) (1743323677/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2605469119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2783291179/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (120376993/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3188273621/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91317897713545462413/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (91317897713545462413/4096000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3612187/1048576) (3625445/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1767/512) (6629/1048576) (by norm_num) hx5
  have hc5r : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1901033591/2000000000) := cos_encl2 _ (1767/512) (isub (-9543878667/10000000000) (-1901033591/2000000000) (imul_py (-4762309239/5000000000) (-595276759/625000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-19260189/10000000000) (19260189/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746576061/2500000000) := sin_encl2 _ (1767/512) (iadd (-388349079/1250000000) (-746576061/2500000000) (imul_py (-3046578879/10000000000) (-3046517997/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-60213753/10000000000) (60213753/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1901033591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-746576061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-260134933/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1023369681/2500000000) := imul_px (-260134933/625000000) (-1023369681/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-677448087/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1286076473/10000000000) := imul_px (-677448087/5000000000) (-1286076473/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1556689809/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-262037509/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1654528651/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (475549287/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101662640524477618419/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (101662640524477618419/4096000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1565029/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12241/2048) (1819/262144) (by norm_num) hx6
  have hc6r : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388992177/2500000000) := cos_encl2 _ (12241/2048) (isub (2378478677/2500000000) (2388992177/2500000000) (imul_nn (2383706733/2500000000) (2383764121/2500000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-653507/312500000) (653507/312500000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736878943/2500000000) := sin_encl2 _ (12241/2048) (iadd (-307991459/1000000000) (-736878943/2500000000) (imul_py (-3013751459/10000000000) (-3013678903/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-66163131/10000000000) (66163131/10000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388992177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736878943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (148972297/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3793504987/10000000000) := imul_nn (148972297/400000000) (3793504987/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-122265693/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1153831541/10000000000) := imul_px (-122265693/1000000000) (-1153831541/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (135476101/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1241658721/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (431871721/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (748365607/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110408995947196410081/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (110408995947196410081/4096000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (955555/524288) (963421/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (937/512) (3933/524288) (by norm_num) hx7
  have hc7r : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245641761/5000000000) := cos_encl2 _ (937/512) (isub (-2636372791/10000000000) (-1245641761/5000000000) (imul_py (-2563864227/10000000000) (-1281896043/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-18127141/2500000000) (18127141/2500000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (302655523/312500000) := sin_encl2 _ (937/512) (iadd (9646238589/10000000000) (302655523/312500000) (imul_nn (9665471679/10000000000) (4832871823/5000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-1923309/1000000000) (1923309/1000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1245641761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (302655523/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-483307287/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-112454529/1250000000) := imul_px (-483307287/5000000000) (-112454529/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (870846861/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1775477219/5000000000) := imul_nn (870846861/2500000000) (1775477219/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (600501521/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (158368121/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (783051833/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (859864009/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (117985433633319163839/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (117985433633319163839/4096000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1925339/524288) (1933605/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7537/2048) (4133/524288) (by norm_num) hx8
  have hc8r : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8543662253/10000000000) := cos_encl2 _ (7537/2048) (isub (-8624796723/10000000000) (-8543662253/10000000000) (imul_py (-8584362853/10000000000) (-8584096123/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-4043387/1000000000) (4043387/1000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12653429/25000000) := sin_encl2 _ (7537/2048) (iadd (-5196873273/10000000000) (-12653429/25000000) (imul_py (-5129202123/10000000000) (-20516171/40000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-1353423/200000000) (1353423/200000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8543662253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-12653429/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2951843271/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2876952741/10000000000) := imul_px (-2951843271/10000000000) (-2876952741/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1778633851/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-68173701/400000000) := imul_px (-1778633851/10000000000) (-68173701/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-1750840229/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1293271531/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1068312657/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (32437219/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31167081323356669719/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (31167081323356669719/1024000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5561151/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10879/2048) (8897/1048576) (by norm_num) hx9
  have hc9r : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5713357137/10000000000) := cos_encl2 _ (10879/2048) (isub (5573061039/10000000000) (5713357137/10000000000) (imul_nn (2821553759/5000000000) (2821655329/5000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-70046479/10000000000) (70046479/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8207305983/10000000000) := sin_encl2 _ (10879/2048) (iadd (-8303368333/10000000000) (-8207305983/10000000000) (imul_py (-4127742871/5000000000) (-4127594287/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-47882591/10000000000) (47882591/10000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5713357137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8207305983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (44111039/250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (920089977/5000000000) := imul_nn (44111039/250000000) (920089977/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1337190341/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2598448441/10000000000) := imul_px (-1337190341/5000000000) (-2598448441/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (13601331/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (546908423/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-67219421/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3470921/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13064637559133606829/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (13064637559133606829/409600000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (251629/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1001/2048) (4627/524288) (by norm_num) hx10
  have hc10r : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870551121/10000000000) := cos_encl2 _ (1001/2048) (isub (4393665333/5000000000) (8870551121/10000000000) (imul_nn (8828768977/10000000000) (882911281/1000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-41438311/10000000000) (41438311/10000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773318081/10000000000) := sin_encl2 _ (1001/2048) (iadd (4617296049/10000000000) (4773318081/10000000000) (imul_nn (2347607819/5000000000) (1173849623/2500000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-77919589/10000000000) (77919589/10000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8870551121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773318081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (526561689/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (541197533/2000000000) := imul_nn (526561689/2000000000) (541197533/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (276681429/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (182014337/1250000000) := imul_nn (276681429/2000000000) (182014337/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (165400611/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (406612011/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (845651777/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (58105751/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68027089941626803863/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (68027089941626803863/2048000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1887879/1048576) (1907065/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1853/1024) (9593/1048576) (by norm_num) hx11
  have hc11r : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1138063181/5000000000) := cos_encl2 _ (1853/1024) (isub (-1227003069/5000000000) (-1138063181/5000000000) (imul_py (-2365115739/10000000000) (-2365016761/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-88890399/10000000000) (88890399/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737924209/10000000000) := sin_encl2 _ (1853/1024) (iadd (969424261/1000000000) (9737924209/10000000000) (imul_nn (9715880103/10000000000) (2429071679/2500000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-21637493/10000000000) (21637493/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1138063181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9737924209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-178175417/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-324386023/5000000000) := imul_px (-178175417/2500000000) (-324386023/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1381591489/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (113124979/400000000) := imul_nn (1381591489/5000000000) (113124979/400000000) hp11 hs11 (by norm_num)
  have hS11 : (483427027/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1302062021/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (721766951/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (17123073/40000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (140991118402268167557/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (140991118402268167557/4096000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3151733/1048576) (3171467/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6175/2048) (9867/1048576) (by norm_num) hx12
  have hc12r : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907844083/10000000000) := cos_encl2 _ (6175/2048) (isub (-9932018669/10000000000) (-9907844083/10000000000) (imul_py (-396806039/400000000) (-9919711777/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-5933847/5000000000) (5933847/5000000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1354539433/10000000000) := sin_encl2 _ (6175/2048) (iadd (1167788247/10000000000) (1354539433/10000000000) (imul_nn (1261135921/10000000000) (1261191759/10000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-46673837/5000000000) (46673837/5000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9907844083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1354539433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-344742563/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2698329419/10000000000) := imul_px (-344742563/1250000000) (-2698329419/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (79509663/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (75226181/2000000000) := imul_nn (79509663/2500000000) (75226181/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-206058099/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-94205377/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3926873407/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (931379831/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145532661592956926661/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (145532661592956926661/4096000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2156983/524288) (2167369/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4223/1024) (5193/524288) (by norm_num) hx13
  have hc13r : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093471141/2000000000) := cos_encl2 _ (4223/1024) (isub (-2816207459/5000000000) (-1093471141/2000000000) (imul_py (-1110004287/2000000000) (-1387437297/2500000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-82393483/10000000000) (82393483/10000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263108927/10000000000) := sin_encl2 _ (4223/1024) (iadd (-1674692273/2000000000) (-8263108927/10000000000) (imul_py (-8318489171/10000000000) (-8318081121/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-27486097/5000000000) (27486097/5000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1093471141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8263108927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1500782737/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1427898697/10000000000) := imul_px (-1500782737/10000000000) (-1427898697/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-223114711/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-43161203/200000000) := imul_px (-223114711/1000000000) (-43161203/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-2325015133/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-761052037/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1695726297/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (499767801/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1871718422812336281/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (1871718422812336281/51200000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2695209/524288) (2705879/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10549/2048) (5335/524288) (by norm_num) hx14
  have hc14r : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (271116099/625000000) := cos_encl2 _ (10549/2048) (isub (4153377361/10000000000) (271116099/625000000) (imul_nn (2122753783/5000000000) (4245727379/10000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-18426041/2000000000) (18426041/2000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90102663/100000000) := sin_encl2 _ (10549/2048) (iadd (-4548570793/5000000000) (-90102663/100000000) (imul_py (-2263484579/2500000000) (-905346957/1000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-4320327/1000000000) (4320327/1000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (271116099/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-90102663/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (65216091/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (69531779/625000000) := imul_nn (65216091/625000000) (69531779/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-2333098037/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1131829441/5000000000) := imul_px (-2333098037/10000000000) (-1131829441/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1281557677/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-40959561/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-31868587/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (235180123/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153652060360285015269/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (153652060360285015269/4096000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6392729/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12507/2048) (10855/1048576) (by norm_num) hx15
  have hc15r : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465807459/2500000000) := cos_encl2 _ (12507/2048) (isub (614149957/625000000) (2465807459/2500000000) (imul_nn (9844550807/10000000000) (9845078341/10000000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-3630299/2000000000) (3630299/2000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651394431/10000000000) := sin_encl2 _ (12507/2048) (iadd (-927661771/5000000000) (-1651394431/10000000000) (imul_py (-438351491/2500000000) (-1753312009/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-50958789/5000000000) (50958789/5000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2465807459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651394431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2381134263/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2441166457/10000000000) := imul_nn (2381134263/10000000000) (2441166457/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-459195789/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-400166097/10000000000) := imul_px (-459195789/10000000000) (-400166097/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (549788293/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2031570847/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1096567529/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-82492987/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78656955755554828119/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (78656955755554828119/2048000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (741973/1048576) (764331/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1471/2048) (11179/1048576) (by norm_num) hx16
  have hc16r : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7599666283/10000000000) := cos_encl2 _ (1471/2048) (isub (7458921591/10000000000) (7599666283/10000000000) (imul_nn (3764539993/5000000000) (470594243/625000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-14031679/2000000000) (14031679/2000000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330520647/5000000000) := sin_encl2 _ (1471/2048) (iadd (1300024251/2000000000) (3330520647/5000000000) (imul_nn (3290197141/5000000000) (6580768267/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-80273027/10000000000) (80273027/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7599666283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3330520647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (174740761/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (909683789/5000000000) := imul_nn (174740761/1000000000) (909683789/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (761394339/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1594659833/10000000000) := imul_nn (761394339/5000000000) (1594659833/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (711746049/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (154037537/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (426221149/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1429673859/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40188422982088076241/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (40188422982088076241/1024000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (811265/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3191/2048) (5631/524288) (by norm_num) hx17
  have hc17r : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (234299327/10000000000) := cos_encl2 _ (3191/2048) (isub (195037/100000000) (234299327/10000000000) (imul_nn (126897853/10000000000) (63452587/5000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-107394153/10000000000) (107394153/10000000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (250013943/250000000) := sin_encl2 _ (3191/2048) (iadd (9997255001/10000000000) (250013943/250000000) (imul_nn (9998617999/10000000000) (4999597361/5000000000) pt63.2 hd17.1 (by norm_num)) (imul_px (-681499/5000000000) (681499/5000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (234299327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (250013943/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (4426429/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (6795651/1250000000) := imul_nn (4426429/10000000000) (6795651/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (2268910289/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (464092149/2000000000) := imul_nn (2268910289/10000000000) (464092149/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (4562257/16000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3905303633/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1347565719/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (937533651/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20499600396402139317/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (820432023479080481/20480000000000000) := imul_nn (20499600396402139317/512000000000000000) (820432023479080481/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (76649/32768) (77367/32768) hx18r (by norm_num)
  have hd18 := dtrig _ (4813/2048) (359/32768) (by norm_num) hx18
  have hc18r : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6949463603/10000000000) := cos_encl2 _ (4813/2048) (isub (-7105765687/10000000000) (-6949463603/10000000000) (imul_py (-7027825533/10000000000) (-7027403757/10000000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-38970077/5000000000) (38970077/5000000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7191042777/10000000000) := sin_encl2 _ (4813/2048) (iadd (281464991/400000000) (7191042777/10000000000) (imul_nn (7113620301/10000000000) (7114047251/10000000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-38497763/5000000000) (38497763/5000000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6949463603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7191042777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1600889297/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-765357351/5000000000) := imul_px (-1600889297/10000000000) (-765357351/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (774956573/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1620101749/10000000000) := imul_nn (774956573/5000000000) (1620101749/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (78157583/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2374588931/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (530630573/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5370236353/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-575095757/5000000000) (-59595157/1000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (29401804767/5000000000) (74430741641/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-14408003673/5000000000) (-6888216159/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (14418705337/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (9256385087/2000000000) := iadd (14418705337/5000000000) (9256385087/2000000000) (iadd (2882670901/500000000) (73834790071/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17322590241/10000000000) (32911477933/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1300604117/5000000000) (-2023029059/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (6974609157/2500000000) (14580915741/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-4908106091/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (7614249539/10000000000) := isub (-4908106091/5000000000) (7614249539/10000000000) (isub (193456193/100000000) (35512686167/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (29179249/400000000) (387715377/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (21469854001/10000000000) (22454388743/10000000000) hT hi18 (by norm_num)
  have hY := iadd (11099667613/5000000000) (23229819497/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4437621357/2000000000) (-21203911493/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-156947357/2000000000) (-738630483/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-10724738151/5000000000) (-5104793677/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923493502141/10000000000) (-240164752677/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (4328842163/10000000000) (3248405457/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (294098974259/10000000000) (307930016043/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (670932937/10000000000) (1052549473/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (73692476799/2500000000) (77245641379/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-520033753/5000000000) (-331311117/5000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-311625518701/10000000000) (-297787605903/10000000000) hw hi18 (by norm_num)
  have hZI := isub (296747538397/10000000000) (310962896467/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18587176421/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (36612732663/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55225199/312500000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (1977863073/1000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18587176421/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (55225199/312500000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (33/64) (67/128) (28385/2048) (3779813/16777216) (18587176421/10000000000) (55225199/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1370980583/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6811443533/10000000000) := imul_px (-1370980583/2000000000) (-6811443533/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-612485911/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-9233939/78125000) := imul_px (-612485911/5000000000) (-9233939/78125000) hp2 hs2 (by norm_num)
  have hS2 : (629019417/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3188556467/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-612485911/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-9233939/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4966536853/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2450561433/5000000000) := imul_px (-4966536853/10000000000) (-2450561433/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (131102553/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2687642911/10000000000) := imul_nn (131102553/500000000) (2687642911/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-227679971/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1712566399/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (698539619/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1505698719/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (224559841/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (455778037/1000000000) := imul_nn (224559841/500000000) (455778037/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (805831033/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (104855363/625000000) := imul_nn (805831033/5000000000) (104855363/625000000) hp4 hs4 (by norm_num)
  have hS4 : (667439263/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2845213971/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (376092663/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3183384527/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-82510237/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4058190977/10000000000) := imul_px (-82510237/200000000) (-4058190977/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-643894031/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-610238709/5000000000) := imul_px (-643894031/5000000000) (-610238709/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-727877399/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-606488503/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (860476621/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1962907109/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1828231333/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (931329513/2500000000) := imul_nn (1828231333/5000000000) (931329513/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-250980813/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-18532457/156250000) := imul_px (-250980813/2000000000) (-18532457/156250000) hp6 hs6 (by norm_num)
  have hS6 : (550176967/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1256170523/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (466049177/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (776829861/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-112647091/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-835242663/10000000000) := imul_px (-112647091/1250000000) (-835242663/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (688825803/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1755125281/5000000000) := imul_nn (688825803/2000000000) (1755125281/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (64976557/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1677098383/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (244386137/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4287080423/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-117229641/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1428479413/5000000000) := imul_px (-117229641/400000000) (-1428479413/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-34102699/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-65268163/400000000) := imul_px (-34102699/200000000) (-65268163/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-326241977/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1179860443/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1102521621/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (663844087/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1691348113/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1765400983/10000000000) := imul_nn (1691348113/10000000000) (1765400983/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1328873101/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2583436779/10000000000) := imul_px (-1328873101/5000000000) (-2583436779/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (15034557/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (29277027/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-5658787/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (71939569/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (652331783/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2681167813/10000000000) := imul_nn (652331783/2500000000) (2681167813/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (52544473/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (692641563/5000000000) := imul_nn (52544473/400000000) (692641563/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (33368317/125000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3266708353/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (172181773/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (291444539/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-649665541/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-587195437/10000000000) := imul_px (-649665541/10000000000) (-587195437/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1361903869/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1393477539/5000000000) := imul_nn (1361903869/5000000000) (1393477539/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2019799819/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (669878229/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3584716603/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4244177773/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1349231389/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2638984513/10000000000) := imul_px (-1349231389/5000000000) (-2638984513/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (9043887/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (821979/19531250) := imul_nn (9043887/250000000) (821979/19531250) hp12 hs12 (by norm_num)
  have hS12 : (-678662959/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (40528403/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3946472083/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4665031021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-377950639/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-360041223/2500000000) := imul_px (-377950639/2500000000) (-360041223/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2159271333/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2087432803/10000000000) := imul_px (-2159271333/10000000000) (-2087432803/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-438093103/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1399636489/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (7148803/40000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1288799109/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (977040461/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (522187921/5000000000) := imul_nn (977040461/10000000000) (522187921/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-576491347/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1119171877/5000000000) := imul_px (-576491347/2500000000) (-1119171877/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-606712527/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-355260647/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-259382319/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (5300851/156250000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2321764479/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (595339711/2500000000) := imul_nn (2321764479/10000000000) (595339711/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-31146801/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-219830207/5000000000) := imul_px (-31146801/625000000) (-219830207/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (44333577/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2026098197/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-508556727/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-2008119/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39328477877803428891/1024000000000000000) := imul_nn (19653495157590031517/512000000000000000) (39328477877803428891/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719969/1048576) (742303/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (357/512) (11167/1048576) (by norm_num) hx16
  have hc16r : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (241699773/312500000) := cos_encl2 _ (357/512) (isub (474824357/625000000) (241699773/312500000) (imul_nn (3832786931/5000000000) (3833004293/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-1367683/200000000) (1367683/200000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502879709/10000000000) := sin_encl2 _ (357/512) (iadd (6339234479/10000000000) (6502879709/10000000000) (imul_nn (3210437513/5000000000) (3210619581/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-81640547/10000000000) (81640547/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (241699773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6502879709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (870831093/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (362388953/2000000000) := imul_nn (870831093/5000000000) (362388953/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1453274881/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (761718421/5000000000) := imul_nn (1453274881/10000000000) (761718421/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2850001611/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1919021481/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (436161427/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (355757723/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160753691928456421029/4096000000000000000) := imul_nn (10041616394667911963/256000000000000000) (160753691928456421029/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (799979/524288) (811285/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3147/2048) (5653/524288) (by norm_num) hx17
  have hc17r : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (449445269/10000000000) := cos_encl2 _ (3147/2048) (isub (29238311/1250000000) (449445269/10000000000) (imul_nn (341665947/10000000000) (34168581/1000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-107759459/10000000000) (107759459/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (624865311/625000000) := sin_encl2 _ (3147/2048) (iadd (39959583/40000000) (624865311/625000000) (imul_nn (999357989/1000000000) (2498540209/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-184207/500000000) (184207/500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (29238311/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (449445269/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (39959583/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (624865311/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (51923741/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (51001617/5000000000) := imul_nn (51923741/10000000000) (51001617/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (554401857/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2269047167/10000000000) := imul_nn (554401857/2500000000) (2269047167/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (362740669/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (985011549/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (530753771/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3692078059/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-938839133/5000000000) (-340069377/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (36740704157/10000000000) (12785938537/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (882703597/10000000000) (867027489/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2234108093/625000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (25758765809/5000000000) := iadd (2234108093/625000000) (25758765809/5000000000) (iadd (34863025891/10000000000) (311146729/62500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40176363003/10000000000) (54578681913/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-35190119/200000000) (-24879083/200000000) hM hI17 (by norm_num)
  have f3 := icmul (9424831569/2500000000) (38573801839/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1423257657/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (18638861587/10000000000) := isub (1423257657/5000000000) (18638861587/10000000000) (isub (41420317153/10000000000) (56338187863/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-48610917/10000000000) (-24339253/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (30702168463/10000000000) (31431510549/10000000000) hT hi17 (by norm_num)
  have hY := iadd (15326778773/5000000000) (981474103/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (179717499/2500000000) (1412978881/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1081342791/10000000000) (-1039503481/10000000000) hM hi17 (by norm_num)
  have hYI := isub (1758373477/10000000000) (311790209/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1921392484309/10000000000) (-29987783581/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (811214447/1250000000) (8657684327/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-19598824719/10000000000) (-996529861/1000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (719582073/5000000000) (196446941/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-18159660573/10000000000) (-20002073/25000000) g1 g2 (by norm_num)
  have g3 := imul_nn (33697031/10000000000) (88311181/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-217986508661/5000000000) (-212803621179/5000000000) hw hi17 (by norm_num)
  have hZI := isub (425640939389/10000000000) (436061328503/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2494140737/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (7230306619/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3685829671/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (19897230381/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2494140737/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3685829671/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (67/128) (17/32) (56739/4096) (1903825/8388608) (2494140737/1250000000) (3685829671/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56739/4096) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56739/4096) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp67 rp68 h1 h2
  have hx2r : (19664238938868947673/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (19664238938868947673/2048000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (869923/262144) (871389/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3401/1024) (733/262144) (by norm_num) hx2
  have hc2r : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833943903/10000000000) := cos_encl2 _ (3401/1024) (isub (-4921988809/5000000000) (-9833943903/10000000000) (imul_py (-9838979993/10000000000) (-1229867691/1250000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-39981/80000000) (39981/80000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175979031/1000000000) := sin_encl2 _ (3401/1024) (iadd (-1814820283/10000000000) (-175979031/1000000000) (imul_py (-1787308791/10000000000) (-893650901/5000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-6877873/2500000000) (6877873/2500000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9833943903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-175979031/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1369715317/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6804644603/10000000000) := imul_px (-1369715317/2000000000) (-6804644603/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-315648211/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1217695337/10000000000) := imul_px (-315648211/2500000000) (-1217695337/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (630284683/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3195355397/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-315648211/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1217695337/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp69 rp70 h1 h2
  have hx3r : (31167081323343506271/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (31167081323343506271/2048000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2780749/1048576) (2789811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (85/32) (4531/1048576) (by norm_num) hx3
  have hc3r : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412455247/5000000000) := cos_encl2 _ (85/32) (isub (-8865309913/10000000000) (-4412455247/5000000000) (imul_py (-8845151493/10000000000) (-4422534457/5000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-1007921/500000000) (1007921/500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351667731/5000000000) := sin_encl2 _ (85/32) (iadd (4626850367/10000000000) (2351667731/5000000000) (imul_nn (4665071137/10000000000) (1166278673/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-3822077/1000000000) (3822077/1000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4412455247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2351667731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4988280851/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4923109953/10000000000) := imul_px (-4988280851/10000000000) (-4923109953/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (129057927/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2646445353/10000000000) := imul_nn (129057927/500000000) (2646445353/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-459214359/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-431938639/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (20602589/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (22324219/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp71 rp72 h1 h2
  have hx4r : (39328477877764278981/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (39328477877764278981/2048000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (370645/1048576) (381995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (735/2048) (5675/1048576) (by norm_num) hx4
  have hc4r : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381893279/10000000000) := cos_encl2 _ (735/2048) (isub (2335934519/2500000000) (9381893279/10000000000) (imul_nn (1872549423/2000000000) (117036053/125000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-19009039/10000000000) (19009039/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (222687117/625000000) := sin_encl2 _ (735/2048) (iadd (692319333/2000000000) (222687117/625000000) (imul_nn (878067387/2500000000) (3512320989/10000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50672883/10000000000) (50672883/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9381893279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (222687117/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2236897851/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (908196511/2000000000) := imul_nn (2236897851/5000000000) (908196511/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1657417637/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (21556807/125000000) := imul_nn (1657417637/10000000000) (21556807/125000000) hp4 hs4 (by norm_num)
  have hS4 : (1318469133/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2813227999/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2975983333/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (197080911/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp73 rp74 h1 h2
  have hx5r : (91317897713545462413/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (91317897713545462413/4096000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3612187/1048576) (3625445/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1767/512) (6629/1048576) (by norm_num) hx5
  have hc5r : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1901033591/2000000000) := cos_encl2 _ (1767/512) (isub (-9543878667/10000000000) (-1901033591/2000000000) (imul_py (-4762309239/5000000000) (-595276759/625000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-19260189/10000000000) (19260189/10000000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746576061/2500000000) := sin_encl2 _ (1767/512) (iadd (-388349079/1250000000) (-746576061/2500000000) (imul_py (-3046578879/10000000000) (-3046517997/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-60213753/10000000000) (60213753/10000000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1901033591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-746576061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-822030531/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-808466079/2000000000) := imul_px (-822030531/2000000000) (-808466079/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-267593343/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-25400137/200000000) := imul_px (-267593343/2000000000) (-25400137/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-1473214389/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-307275599/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (819008309/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (941643863/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (101662640524477618419/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (101662640524477618419/4096000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1565029/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12241/2048) (1819/262144) (by norm_num) hx6
  have hc6r : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388992177/2500000000) := cos_encl2 _ (12241/2048) (isub (2378478677/2500000000) (2388992177/2500000000) (imul_nn (2383706733/2500000000) (2383764121/2500000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-653507/312500000) (653507/312500000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736878943/2500000000) := sin_encl2 _ (12241/2048) (iadd (-307991459/1000000000) (-736878943/2500000000) (imul_py (-3013751459/10000000000) (-3013678903/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-66163131/10000000000) (66163131/10000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388992177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736878943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3672537583/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (374077269/1000000000) := imul_nn (3672537583/10000000000) (374077269/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1205661167/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1137792673/10000000000) := imul_px (-1205661167/10000000000) (-1137792673/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1099661597/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1255835147/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (432355451/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (745495053/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp77 rp78 h1 h2
  have hx7r : (110408995947196410081/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (110408995947196410081/4096000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (955555/524288) (963421/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (937/512) (3933/524288) (by norm_num) hx7
  have hc7r : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245641761/5000000000) := cos_encl2 _ (937/512) (isub (-2636372791/10000000000) (-1245641761/5000000000) (imul_py (-2563864227/10000000000) (-1281896043/5000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-18127141/2500000000) (18127141/2500000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (302655523/312500000) := sin_encl2 _ (937/512) (iadd (9646238589/10000000000) (302655523/312500000) (imul_nn (9665471679/10000000000) (4832871823/5000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-1923309/1000000000) (1923309/1000000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1245641761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (302655523/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-952030719/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-886063017/10000000000) := imul_px (-952030719/10000000000) (-886063017/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1715416009/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3497379201/10000000000) := imul_nn (1715416009/5000000000) (3497379201/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (49891699/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1625607277/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3863187469/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2121437127/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp79 rp80 h1 h2
  have hx8r : (117985433633319163839/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (117985433633319163839/4096000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1925339/524288) (1933605/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7537/2048) (4133/524288) (by norm_num) hx8
  have hc8r : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8543662253/10000000000) := cos_encl2 _ (7537/2048) (isub (-8624796723/10000000000) (-8543662253/10000000000) (imul_py (-8584362853/10000000000) (-8584096123/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-4043387/1000000000) (4043387/1000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12653429/25000000) := sin_encl2 _ (7537/2048) (iadd (-5196873273/10000000000) (-12653429/25000000) (imul_py (-5129202123/10000000000) (-20516171/40000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-1353423/200000000) (1353423/200000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8543662253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-12653429/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2904276153/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-707648093/2500000000) := imul_px (-2904276153/10000000000) (-707648093/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-109373267/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1676878067/10000000000) := imul_px (-109373267/625000000) (-1676878067/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-828491839/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-240997019/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2113215197/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2565996187/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (31167081323356669719/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (31167081323356669719/1024000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5561151/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10879/2048) (8897/1048576) (by norm_num) hx9
  have hc9r : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5713357137/10000000000) := cos_encl2 _ (10879/2048) (isub (5573061039/10000000000) (5713357137/10000000000) (imul_nn (2821553759/5000000000) (2821655329/5000000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-70046479/10000000000) (70046479/10000000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8207305983/10000000000) := sin_encl2 _ (10879/2048) (iadd (-8303368333/10000000000) (-8207305983/10000000000) (imul_py (-4127742871/5000000000) (-4127594287/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-47882591/10000000000) (47882591/10000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5713357137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8207305983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (867205897/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1808861271/10000000000) := imul_nn (867205897/5000000000) (1808861271/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2628864437/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-510844873/2000000000) := imul_px (-2628864437/10000000000) (-510844873/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (19357029/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (37742261/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-12891231/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5885911/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (13064637559133606829/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (13064637559133606829/409600000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (251629/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1001/2048) (4627/524288) (by norm_num) hx10
  have hc10r : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870551121/10000000000) := cos_encl2 _ (1001/2048) (isub (4393665333/5000000000) (8870551121/10000000000) (imul_nn (8828768977/10000000000) (882911281/1000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-41438311/10000000000) (41438311/10000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773318081/10000000000) := sin_encl2 _ (1001/2048) (iadd (4617296049/10000000000) (4773318081/10000000000) (imul_nn (2347607819/5000000000) (1173849623/2500000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-77919589/10000000000) (77919589/10000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8870551121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773318081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (646467533/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1328872557/5000000000) := imul_nn (646467533/2500000000) (1328872557/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (271748689/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (715077487/5000000000) := imul_nn (271748689/2000000000) (715077487/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (332912281/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (326162129/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (168618841/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (360481699/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp85 rp86 h1 h2
  have hx11r : (68027089941626803863/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (68027089941626803863/2048000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1887879/1048576) (1907065/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1853/1024) (9593/1048576) (by norm_num) hx11
  have hc11r : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1138063181/5000000000) := cos_encl2 _ (1853/1024) (isub (-1227003069/5000000000) (-1138063181/5000000000) (imul_py (-2365115739/10000000000) (-2365016761/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-88890399/10000000000) (88890399/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737924209/10000000000) := sin_encl2 _ (1853/1024) (iadd (969424261/1000000000) (9737924209/10000000000) (imul_nn (9715880103/10000000000) (2429071679/2500000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-21637493/10000000000) (21637493/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1138063181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9737924209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-699474457/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-318365701/5000000000) := imul_px (-699474457/10000000000) (-318365701/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (677975177/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (693909149/2500000000) := imul_nn (677975177/2500000000) (693909149/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1963823791/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (82027809/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3554994913/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (16474857/39062500) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp87 rp88 h1 h2
  have hx12r : (140991118402268167557/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (140991118402268167557/4096000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3151733/1048576) (3171467/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6175/2048) (9867/1048576) (by norm_num) hx12
  have hc12r : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907844083/10000000000) := cos_encl2 _ (6175/2048) (isub (-9932018669/10000000000) (-9907844083/10000000000) (imul_py (-396806039/400000000) (-9919711777/10000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-5933847/5000000000) (5933847/5000000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1354539433/10000000000) := sin_encl2 _ (6175/2048) (iadd (1167788247/10000000000) (1354539433/10000000000) (imul_nn (1261135921/10000000000) (1261191759/10000000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-46673837/5000000000) (46673837/5000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9907844083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1354539433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2704916153/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-330806383/1250000000) := imul_px (-2704916153/10000000000) (-330806383/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (311924009/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (368899387/10000000000) := imul_nn (311924009/10000000000) (368899387/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-370546181/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-2695147/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1933459461/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4586462779/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp89 rp90 h1 h2
  have hx13r : (145532661592956926661/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (145532661592956926661/4096000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2156983/524288) (2167369/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4223/1024) (5193/524288) (by norm_num) hx13
  have hc13r : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093471141/2000000000) := cos_encl2 _ (4223/1024) (isub (-2816207459/5000000000) (-1093471141/2000000000) (imul_py (-1110004287/2000000000) (-1387437297/2500000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-82393483/10000000000) (82393483/10000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263108927/10000000000) := sin_encl2 _ (4223/1024) (iadd (-1674692273/2000000000) (-8263108927/10000000000) (imul_py (-8318489171/10000000000) (-8318081121/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-27486097/5000000000) (27486097/5000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1093471141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8263108927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1471008571/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-349892573/2500000000) := imul_px (-1471008571/10000000000) (-349892573/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2186883179/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2115245907/10000000000) := imul_px (-2186883179/10000000000) (-2115245907/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2212100933/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-355282867/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1680035743/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (308902109/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (1871718422812336281/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (1871718422812336281/51200000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2695209/524288) (2705879/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10549/2048) (5335/524288) (by norm_num) hx14
  have hc14r : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (271116099/625000000) := cos_encl2 _ (10549/2048) (isub (4153377361/10000000000) (271116099/625000000) (imul_nn (2122753783/5000000000) (4245727379/10000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-18426041/2000000000) (18426041/2000000000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90102663/100000000) := sin_encl2 _ (10549/2048) (iadd (-4548570793/5000000000) (-90102663/100000000) (imul_py (-2263484579/2500000000) (-905346957/1000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-4320327/1000000000) (4320327/1000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (271116099/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-90102663/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (255541007/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (544902957/5000000000) := imul_nn (255541007/2500000000) (544902957/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1142743683/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6929579/31250000) := imul_px (-1142743683/5000000000) (-6929579/31250000) hp14 hs14 (by norm_num)
  have hS14 : (-237987381/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-165662777/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-605451623/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31718949/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp93 rp94 h1 h2
  have hx15r : (153652060360285015269/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (153652060360285015269/4096000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6392729/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12507/2048) (10855/1048576) (by norm_num) hx15
  have hc15r : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465807459/2500000000) := cos_encl2 _ (12507/2048) (isub (614149957/625000000) (2465807459/2500000000) (imul_nn (9844550807/10000000000) (9845078341/10000000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-3630299/2000000000) (3630299/2000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651394431/10000000000) := sin_encl2 _ (12507/2048) (iadd (-927661771/5000000000) (-1651394431/10000000000) (imul_py (-438351491/2500000000) (-1753312009/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-50958789/5000000000) (50958789/5000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2465807459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651394431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2331286589/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2390061981/10000000000) := imul_nn (2331286589/10000000000) (2390061981/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-449582777/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-7835777/200000000) := imul_px (-449582777/10000000000) (-7835777/200000000) hp15 hs15 (by norm_num)
  have hS15 : (285337421/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2058736427/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1318793/12500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-69018629/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (78656955755554828119/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (78656955755554828119/2048000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (741973/1048576) (764331/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1471/2048) (11179/1048576) (by norm_num) hx16
  have hc16r : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7599666283/10000000000) := cos_encl2 _ (1471/2048) (isub (7458921591/10000000000) (7599666283/10000000000) (imul_nn (3764539993/5000000000) (470594243/625000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-14031679/2000000000) (14031679/2000000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330520647/5000000000) := sin_encl2 _ (1471/2048) (iadd (1300024251/2000000000) (3330520647/5000000000) (imul_nn (3290197141/5000000000) (6580768267/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-80273027/10000000000) (80273027/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7599666283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3330520647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (854982051/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1780382249/10000000000) := imul_nn (854982051/5000000000) (1780382249/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1490158311/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (390122383/2500000000) := imul_nn (1490158311/10000000000) (390122383/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1425656893/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (959779669/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (435123911/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (711226137/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp97 rp98 h1 h2
  have hx17r : (40188422982088076241/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (40188422982088076241/1024000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (811265/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3191/2048) (5631/524288) (by norm_num) hx17
  have hc17r : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (234299327/10000000000) := cos_encl2 _ (3191/2048) (isub (195037/100000000) (234299327/10000000000) (imul_nn (126897853/10000000000) (63452587/5000000000) pt63.1 hd17.1 (by norm_num)) (imul_px (-107394153/10000000000) (107394153/10000000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (250013943/250000000) := sin_encl2 _ (3191/2048) (iadd (9997255001/10000000000) (250013943/250000000) (imul_nn (9998617999/10000000000) (4999597361/5000000000) pt63.2 hd17.1 (by norm_num)) (imul_px (-681499/5000000000) (681499/5000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (234299327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (250013943/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (4329529/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (26587541/5000000000) := imul_nn (4329529/10000000000) (26587541/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (138702567/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1134831417/5000000000) := imul_nn (138702567/625000000) (1134831417/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (571128663/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1946146879/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2654364983/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (923028777/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp99 rp100 h1 h2
  have hx18r : (20499600396402139317/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (820432023479080481/20480000000000000) := imul_nn (20499600396402139317/512000000000000000) (820432023479080481/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (76649/32768) (77367/32768) hx18r (by norm_num)
  have hd18 := dtrig _ (4813/2048) (359/32768) (by norm_num) hx18
  have hc18r : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6949463603/10000000000) := cos_encl2 _ (4813/2048) (isub (-7105765687/10000000000) (-6949463603/10000000000) (imul_py (-7027825533/10000000000) (-7027403757/10000000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-38970077/5000000000) (38970077/5000000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7191042777/10000000000) := sin_encl2 _ (4813/2048) (iadd (281464991/400000000) (7191042777/10000000000) (imul_nn (7113620301/10000000000) (7114047251/10000000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-38497763/5000000000) (38497763/5000000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7105765687/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6949463603/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (281464991/400000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7191042777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1565144499/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-149653697/1000000000) := imul_px (-1565144499/10000000000) (-149653697/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (5919167/39062500) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1583927973/10000000000) := imul_nn (5919167/39062500) (1583927973/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (5041011/39062500) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (598939197/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (833934347/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5276043081/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-228345569/2000000000) (-15123033/250000000) hM hS18 (by norm_num)
  have e2 := imul_nn (288797613/50000000) (73125235769/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-14086300491/5000000000) (-1346883273/500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (28445193773/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (45582648989/10000000000) := iadd (28445193773/10000000000) (45582648989/10000000000) (iadd (11323558951/2000000000) (72520314449/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3575274039/2000000000) (33204861537/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2514364281/10000000000) (-15636269/80000000) hM hI18 (by norm_num)
  have f3 := icmul (53272503/19531250) (14255351757/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-4339899847/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (4221852141/5000000000) := isub (-4339899847/5000000000) (4221852141/5000000000) (isub (991545191/500000000) (17859612909/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (87687713/1250000000) (93236147/1250000000) hM hr18 (by norm_num)
  have u2 := imul_nn (839619041/400000000) (10976512577/5000000000) hT hi18 (by norm_num)
  have hY := iadd (21691977729/10000000000) (2269891433/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5423172193/2500000000) (-20730471469/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-30193627/400000000) (-17757501/250000000) hM hi18 (by norm_num)
  have hYI := isub (-5245597183/2500000000) (-9987815397/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-60109057501/312500000) (-1921314359307/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1623315811/2500000000) (8662414551/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (287531796969/10000000000) (301053954201/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (983928563/10000000000) (1372064073/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (72128931383/2500000000) (151213009137/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1355793049/10000000000) (-19434817/200000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-304666936341/10000000000) (-291138062137/10000000000) hw hi18 (by norm_num)
  have hZI := isub (9055695909/312500000) (303695195491/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18431457559/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (1806839029/500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1324800141/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (5085223731/2500000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18431457559/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1324800141/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (67/128) (17/32) (28385/2048) (3695417/16777216) (18431457559/10000000000) (1324800141/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-687969711/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6835320607/10000000000) := imul_px (-687969711/1000000000) (-6835320607/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1303158857/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-251519139/2000000000) := imul_px (-1303158857/10000000000) (-251519139/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (312030289/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3164679393/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1303158857/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-251519139/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2526432439/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1246844951/2500000000) := imul_px (-2526432439/5000000000) (-1246844951/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (512396803/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2627520011/10000000000) := imul_nn (512396803/2000000000) (2627520011/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-483140497/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1822700411/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (629412579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (342481079/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (562982493/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4571838651/10000000000) := imul_nn (562982493/1250000000) (4571838651/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1724488173/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (89599493/500000000) := imul_nn (1724488173/10000000000) (89599493/500000000) hp4 hs4 (by norm_num)
  have hS4 : (642824489/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8591057/31250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2983313331/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (49404909/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-207330957/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4077511099/10000000000) := imul_px (-207330957/500000000) (-4077511099/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-87712759/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1334128491/10000000000) := imul_px (-87712759/625000000) (-1334128491/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-49228787/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1328372859/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1579909187/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (365557137/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3740570901/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (952255017/2500000000) := imul_nn (3740570901/10000000000) (952255017/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-234096561/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-551501149/5000000000) := imul_px (-234096561/2000000000) (-551501149/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2165249717/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2480647209/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (204713191/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (724783387/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12725487/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-9510433/100000000) := imul_px (-12725487/125000000) (-9510433/100000000) hp7 hc7 (by norm_num)
  have hi7 : (3469148231/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3537114901/10000000000) := imul_nn (3469148231/10000000000) (3537114901/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1147210757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1529603909/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3878574613/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (266368643/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1462293357/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1424545379/5000000000) := imul_px (-1462293357/5000000000) (-1424545379/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-91218987/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1749238841/10000000000) := imul_px (-91218987/500000000) (-1749238841/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1777375957/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1319486849/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2054194873/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2512659447/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1807766179/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (941941941/5000000000) := imul_nn (1807766179/10000000000) (941941941/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-82633257/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1284005853/5000000000) := imul_px (-82633257/312500000) (-1284005853/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (15195111/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (564397033/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-590069351/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-55352259/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1303678021/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1340359531/5000000000) := imul_nn (1303678021/5000000000) (1340359531/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (357517637/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (60113749/400000000) := imul_nn (357517637/2500000000) (60113749/400000000) hp10 hs10 (by norm_num)
  have hS10 : (329718283/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (649023219/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (840001197/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (723745733/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-381645763/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-139792513/2000000000) := imul_px (-381645763/5000000000) (-139792513/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1375069211/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1407839463/5000000000) := imul_nn (1375069211/5000000000) (1407839463/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (937227369/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (254615353/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3590139619/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (532896299/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt111.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt111.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt111.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt111.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-552737013/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-338098769/1250000000) := imul_px (-552737013/2000000000) (-338098769/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (26584349/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (12972683/400000000) := imul_nn (26584349/1000000000) (12972683/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-889230327/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-79318311/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3855983109/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4587487467/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt112.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt112.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt112.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt112.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1457226689/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-6925913/50000000) := imul_px (-1457226689/10000000000) (-6925913/50000000) hp13 hc13 (by norm_num)
  have hi13 : (-2259003241/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1093273109/5000000000) := imul_px (-2259003241/10000000000) (-1093273109/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-293307127/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-771909611/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (399244967/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2400941249/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt113.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt113.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt113.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt113.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1089103083/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1158438869/10000000000) := imul_nn (1089103083/10000000000) (1158438869/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-577813263/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2241443497/10000000000) := imul_px (-577813263/2500000000) (-2241443497/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1257353933/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-385380353/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-22321037/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (19937219/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt114.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (477971473/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1224515139/5000000000) := imul_nn (477971473/2000000000) (1224515139/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-409193693/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-87775713/2500000000) := imul_px (-409193693/10000000000) (-87775713/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (141562929/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (82545997/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1123466877/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-1916051/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39371453002998159369/1024000000000000000) := imul_nn (7869993088074953017/204800000000000000) (39371453002998159369/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (95497/131072) (98295/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (757/1024) (1399/131072) (by norm_num) hx16
  have hc16r : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (746159979/1000000000) := cos_encl2 _ (757/1024) (isub (1463471069/2000000000) (746159979/1000000000) (imul_nn (7389267101/10000000000) (3694844017/5000000000) pt115.1 hd16.1 (by norm_num)) (imul_px (-17977939/2500000000) (17977939/2500000000) pt115.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1704067611/2500000000) := sin_encl2 _ (757/1024) (iadd (6658138657/10000000000) (1704067611/2500000000) (imul_nn (3368506331/5000000000) (6737396439/10000000000) pt115.2 hd16.1 (by norm_num)) (imul_px (-15774801/2000000000) (15774801/2000000000) pt115.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (746159979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1704067611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1714242771/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (446578581/2500000000) := imul_nn (1714242771/10000000000) (446578581/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1559807543/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (407955461/2500000000) := imul_nn (1559807543/10000000000) (407955461/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2846746203/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3849964249/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (218170333/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (180027093/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160929351155787961911/4096000000000000000) := imul_nn (4021038038550450463/102400000000000000) (160929351155787961911/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1667599/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3235/2048) (11279/1048576) (by norm_num) hx17
  have hc17r : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (981591/500000000) := cos_encl2 _ (3235/2048) (isub (-39098961/2000000000) (981591/500000000) (imul_py (-87934037/10000000000) (-21982237/2500000000) pt116.1 hd17.1 (by norm_num)) (imul_px (-1680637/156250000) (1680637/156250000) pt116.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000111847/2000000000) := sin_encl2 _ (3235/2048) (iadd (9998089021/10000000000) (2000111847/2000000000) (imul_nn (9999034883/10000000000) (9999613373/10000000000) pt116.2 hd17.1 (by norm_num)) (imul_nx (-472931/5000000000) (472931/5000000000) pt116.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (981591/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2000111847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-45361273/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (4555233/10000000000) := imul_px (-45361273/10000000000) (4555233/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2269099573/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2320461097/10000000000) := imul_nn (2269099573/10000000000) (2320461097/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (280138493/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1927259741/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2705440239/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3760677841/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (2051080058696398331/51200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8208800311015545253/204800000000000000) := imul_nn (2051080058696398331/51200000000000000) (8208800311015545253/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2475731/1048576) (2498861/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2429/1024) (11565/1048576) (by norm_num) hx18
  have hc18r : (-145183433/200000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1776313389/2500000000) := cos_encl2 _ (2429/1024) (isub (-145183433/200000000) (-1776313389/2500000000) (imul_py (-7182431029/10000000000) (-7181994177/10000000000) pt117.1 hd18.1 (by norm_num)) (imul_px (-76740621/10000000000) (76740621/10000000000) pt117.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (137565649/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7037139209/10000000000) := sin_encl2 _ (2429/1024) (iadd (137565649/200000000) (7037139209/10000000000) (imul_nn (6957499231/10000000000) (1739480607/2500000000) pt117.2 hd18.1 (by norm_num)) (imul_nx (-79216781/10000000000) (79216781/10000000000) pt117.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-145183433/200000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1776313389/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (137565649/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7037139209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1635450803/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-195628697/1250000000) := imul_px (-1635450803/10000000000) (-195628697/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (378759019/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (317085627/2000000000) := imul_nn (378759019/2500000000) (317085627/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1165934127/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1144744953/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (844095263/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (668263247/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp119 rp120 h1 h2
  have hx19r : (16715580084722537823/409600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20905884806960481517/512000000000000000) := imul_nn (16715580084722537823/409600000000000000) (20905884806960481517/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (407687/131072) (410617/131072) hx19r (by norm_num)
  have hd19 := dtrig _ (6393/2048) (1465/131072) (by norm_num) hx19
  have hc19r : (-10000234393/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9995136981/10000000000) := cos_encl2 _ (6393/2048) (isub (-10000234393/10000000000) (-9995136981/10000000000) (imul_py (-4998998971/5000000000) (-1249671679/1250000000) pt118.1 hd19.1 (by norm_num)) (imul_px (-2236451/10000000000) (2236451/10000000000) pt118.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (88332117/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311841123/10000000000) := sin_encl2 _ (6393/2048) (iadd (88332117/10000000000) (311841123/10000000000) (imul_nn (20008037/1000000000) (20009287/1000000000) pt118.2 hd19.1 (by norm_num)) (imul_nx (-111748253/10000000000) (111748253/10000000000) pt118.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-10000234393/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9995136981/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (88332117/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (311841123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2191054321/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-267516677/1250000000) := imul_px (-2191054321/10000000000) (-267516677/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (18913449/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (68324483/10000000000) := imul_nn (18913449/10000000000) (68324483/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-512560097/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (14935649/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1059847441/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5414430459/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-1446891/200000000) (248271297/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (14689340631/2500000000) (9385530533/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-41630032099/10000000000) (-5082816863/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (136439887/80000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17459125977/5000000000) := iadd (136439887/80000000) (17459125977/5000000000) (iadd (29342508987/5000000000) (37790393429/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7107892107/5000000000) (517797729/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1311307377/5000000000) (-252541773/1250000000) hM hI19 (by norm_num)
  have f3 := icmul (359355531/10000000000) (1298165177/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-13493615207/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (4334450139/10000000000) := isub (-13493615207/10000000000) (4334450139/10000000000) (isub (-1219545003/1000000000) (469380567/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1019907331/10000000000) (1061291937/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (262137817/10000000000) (473742549/5000000000) hT hi19 (by norm_num)
  have hY := iadd (320511287/2500000000) (401755407/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-15192148009/5000000000) (-29661956549/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-2068417/625000000) (-28167/31250000) hM hi19 (by norm_num)
  have hYI := isub (-15187641289/5000000000) (-29628861877/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962796001733/5000000000) (-1923415377139/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (173248291/400000000) (3250179291/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (205818276073/5000000000) (412019207/9765625) hw hr19 (by norm_num)
  have g2 := imul_nn (4095903/5000000000) (11103341/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (25727796497/625000000) (105488020333/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-356065969/2500000000) (-463468071/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-13156507811/10000000000) (-454730233/1250000000) hw hi19 (by norm_num)
  have hZI := isub (553394497/2500000000) (12229571669/10000000000) g3 g4 (by norm_num)
  have hPR2 : (446401419/250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (9031974101/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (665262203/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (19575729901/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (446401419/250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (665262203/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (33/64) (67/128) (56801/4096) (3675893/16777216) (446401419/250000000) (665262203/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt121.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt121.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt121.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt121.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6872640279/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1365685643/2000000000) := imul_px (-6872640279/10000000000) (-1365685643/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1339187829/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-647594827/5000000000) := imul_px (-1339187829/10000000000) (-647594827/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3127359721/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (634314357/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1339187829/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-647594827/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt122.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt122.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt122.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt122.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1268526579/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-156527057/312500000) := imul_px (-1268526579/2500000000) (-156527057/312500000) hp3 hc3 (by norm_num)
  have hi3 : (1260189763/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2585605957/10000000000) := imul_nn (1260189763/5000000000) (2585605957/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-389349319/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1837294039/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1181191697/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1290416303/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt123.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt123.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt123.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt123.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4485332309/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (910767451/2000000000) := imul_nn (4485332309/10000000000) (910767451/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1770486697/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1838866593/10000000000) := imul_nn (1770486697/10000000000) (1838866593/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1269292857/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (169783951/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1475839197/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (195580181/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt124.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt124.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt124.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt124.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1032445421/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-406032769/1000000000) := imul_px (-1032445421/2500000000) (-406032769/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1453597377/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-276823453/2000000000) := imul_px (-1453597377/10000000000) (-276823453/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-159119597/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-671892237/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1498081017/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1745165631/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt125.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt125.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt125.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt125.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3755974397/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3823982717/10000000000) := imul_nn (3755974397/10000000000) (3823982717/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1118603243/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-210291919/2000000000) := imul_px (-1118603243/10000000000) (-210291919/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2164778427/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2480198243/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (189738887/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (173426509/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt126.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt126.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt126.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt126.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1069421507/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1002072037/10000000000) := imul_px (-1069421507/10000000000) (-1002072037/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3454120427/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (704511991/2000000000) := imul_nn (3454120427/10000000000) (704511991/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (27383923/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (739063103/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3833598201/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4216265991/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt127.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt127.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt127.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt127.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-724164551/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2820491447/10000000000) := imul_px (-724164551/2500000000) (-2820491447/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-934863567/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-179366161/1000000000) := imul_px (-934863567/5000000000) (-179366161/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-450325321/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1342365241/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1963871067/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2422604381/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt128.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt128.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt128.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt128.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (74023671/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (240883671/1250000000) := imul_nn (74023671/400000000) (240883671/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2613423223/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1268431523/5000000000) := imul_px (-2613423223/10000000000) (-1268431523/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (49290491/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (584704127/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-162388039/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-22851733/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt129.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt129.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt129.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt129.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2580778599/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1327471183/5000000000) := imul_nn (2580778599/10000000000) (1327471183/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1475731951/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (387418969/2500000000) := imul_nn (1475731951/10000000000) (387418969/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (263006909/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3239646493/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (165235959/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1435417211/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt130.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt130.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt130.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt130.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-814020283/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-748543203/10000000000) := imul_px (-814020283/10000000000) (-748543203/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2736091391/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2802417687/10000000000) := imul_nn (2736091391/10000000000) (2802417687/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1816048807/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (249110329/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1781135593/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2118917449/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt131.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt131.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt131.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt131.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2768185073/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-677571013/2500000000) := imul_px (-2768185073/10000000000) (-677571013/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (216099933/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (68122501/2500000000) := imul_nn (216099933/10000000000) (68122501/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-476068133/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-109590381/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3778371119/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2255162451/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt132.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt132.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt132.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt132.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-353327953/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-53669747/400000000) := imul_px (-353327953/2500000000) (-53669747/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-114306641/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-138378989/625000000) := imul_px (-114306641/500000000) (-138378989/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-1182724039/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1560924437/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1492238299/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1148130539/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt133.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt133.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt133.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt133.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (226861611/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1203909303/10000000000) := imul_nn (226861611/2000000000) (1203909303/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1144239307/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1109166439/5000000000) := imul_px (-1144239307/5000000000) (-1109166439/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1231140023/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-178507567/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-159248063/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (389641/50000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt134.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt134.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt134.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt134.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (299696773/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2455865389/10000000000) := imul_nn (299696773/1250000000) (2455865389/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-22438707/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-301892127/10000000000) := imul_px (-22438707/625000000) (-301892127/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1166434161/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (419770051/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1155259627/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-223963927/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78742906005944232221/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (78742906005944232221/2048000000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (785979/1048576) (808389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1557/2048) (11205/1048576) (by norm_num) hx16
  have hc16r : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1830061981/2500000000) := cos_encl2 _ (1557/2048) (isub (7172559653/10000000000) (1830061981/2500000000) (imul_nn (7246196917/10000000000) (362330533/500000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-4602329/625000000) (4602329/625000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (348424567/500000000) := sin_encl2 _ (1557/2048) (iadd (1703306121/2500000000) (348424567/500000000) (imul_nn (6890661191/10000000000) (6891054633/10000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-77436707/10000000000) (77436707/10000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1830061981/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (348424567/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1680321367/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (438118637/2500000000) := imul_nn (1680321367/10000000000) (438118637/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (12769117/80000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (417065919/2500000000) := imul_nn (12769117/80000000) (417065919/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (355844441/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3851324803/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (220439999/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1444299749/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40232337788920933019/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (40232337788920933019/1024000000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1667525/1048576) (1690171/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3279/2048) (11323/1048576) (by norm_num) hx17
  have hc17r : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-97389979/5000000000) := cos_encl2 _ (3279/2048) (isub (-41066771/1000000000) (-97389979/5000000000) (imul_py (-15136633/500000000) (-2364961/78125000) pt136.1 hd17.1 (by norm_num)) (imul_px (-2158701/200000000) (2158701/200000000) pt136.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999342821/5000000000) := sin_encl2 _ (3279/2048) (iadd (1998312957/2000000000) (4999342821/5000000000) (imul_nn (999483383/1000000000) (9995416597/10000000000) pt136.2 hd17.1 (by norm_num)) (imul_nx (-653809/2000000000) (653809/2000000000) pt136.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-97389979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4999342821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-23822129/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-44205959/10000000000) := imul_px (-23822129/2500000000) (-44205959/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (566904719/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2320026361/10000000000) := imul_nn (566904719/2500000000) (2320026361/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (687866753/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (951779711/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1354249437/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (376432611/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20522000777525827303/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16041563256328683/400000000000000) := imul_nn (20522000777525827303/512000000000000000) (16041563256328683/400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2498669/1048576) (2522003/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4903/2048) (11667/1048576) (by norm_num) hx18
  have hc18r : (-1481842391/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1814368027/2500000000) := cos_encl2 _ (4903/2048) (isub (-1481842391/2000000000) (-1814368027/2500000000) (imul_py (-1466713801/2000000000) (-3666557529/5000000000) pt137.1 hd18.1 (by norm_num)) (imul_px (-1512859/200000000) (1512859/200000000) pt137.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6716420559/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3440017781/5000000000) := sin_encl2 _ (4903/2048) (iadd (6716420559/10000000000) (3440017781/5000000000) (imul_nn (6798017649/10000000000) (849804809/1250000000) pt137.2 hd18.1 (by norm_num)) (imul_nx (-8159709/1000000000) (8159709/1000000000) pt137.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1481842391/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1814368027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6716420559/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3440017781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-333850809/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1598557801/10000000000) := imul_px (-333850809/2000000000) (-1598557801/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (739691887/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1550033561/10000000000) := imul_nn (739691887/5000000000) (1550033561/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1082212967/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2208561043/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (523485331/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5314359671/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp119 rp120 h1 h2
  have hx19r : (167247078455579508699/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (40854090835946787/1000000000000000) := imul_nn (167247078455579508699/4096000000000000000) (40854090835946787/1000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3284863/1048576) (3308673/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6439/2048) (11905/1048576) (by norm_num) hx19
  have hc19r : (-10000248177/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999523637/5000000000) := cos_encl2 _ (6439/2048) (isub (-10000248177/10000000000) (-4999523637/5000000000) (imul_py (-499998499/500000000) (-9999325471/10000000000) pt138.1 hd19.1 (by norm_num)) (imul_nx (-278197/10000000000) (278197/10000000000) pt138.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-27607543/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1112913/125000000) := sin_encl2 _ (6439/2048) (iadd (-27607543/2000000000) (1112913/125000000) (imul_py (-3062891/1250000000) (-24501547/10000000000) pt138.2 hd19.1 (by norm_num)) (imul_nx (-113534587/10000000000) (113534587/10000000000) pt138.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-10000248177/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4999523637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-27607543/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1112913/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2191057341/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1070485339/5000000000) := imul_px (-2191057341/10000000000) (-1070485339/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-6048821/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (9753583/5000000000) := imul_px (-6048821/2000000000) (9753583/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-554422187/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (13518073/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4157638543/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5333866837/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-8184771/2500000000) (268548247/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (57655768281/10000000000) (18501850591/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-41630089479/10000000000) (-20339221441/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (7996469859/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (4233256997/1250000000) := iadd (7996469859/5000000000) (4233256997/1250000000) (iadd (57623029197/10000000000) (37272249429/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1538521569/1000000000) (187563263/2000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-10334367/40000000) (-990687309/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-114927599/2000000000) (185318077/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-6887238613/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (204802303/500000000) := isub (-6887238613/5000000000) (204802303/500000000) (isub (-837740067/625000000) (704281613/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (510153169/5000000000) (5306467/50000000) hM hr19 (by norm_num)
  have u2 := imul_px (-419636957/10000000000) (270661929/10000000000) hT hi19 (by norm_num)
  have hY := iadd (600669381/10000000000) (1331955329/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30400920607/10000000000) (-29689764521/10000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-590549/625000000) (14649489/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-1900973131/625000000) (-29680315737/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927691650391/10000000000) (-30086154351/156250000) hm hsq (by norm_num)
  have hwi := imul_nn (4333572387/10000000000) (333/512) hT h2s (by norm_num)
  have g1 := imul_nx (412246875387/10000000000) (211184147089/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-19670483/10000000000) (6343639/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (51528400613/1250000000) (26398811341/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-712521577/5000000000) (-927805141/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-3760380103/10000000000) (5830130869/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-7255174023/10000000000) (1416287481/5000000000) g3 g4 (by norm_num)
  have hPR2 : (17134976109/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (35418269451/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1033859703/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (19316254683/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17134976109/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1033859703/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (33/64) (67/128) (111/8) (3675893/16777216) (17134976109/10000000000) (1033859703/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_G4x_c36
end EM

#print axioms EM.RB2_G4x_c36.tile0
#print axioms EM.RB2_G4x_c36.tile1
#print axioms EM.RB2_G4x_c36.tile2
#print axioms EM.RB2_G4x_c36.tile3
#print axioms EM.RB2_G4x_c36.tile4
#print axioms EM.RB2_G4x_c36.tile5
