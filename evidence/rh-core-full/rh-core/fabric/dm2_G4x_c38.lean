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
namespace RB2_G4x_c38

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

theorem pt0 : ((-4933250449/5000000000) ≤ Real.cos (6769/2048) ∧ Real.cos (6769/2048) ≤ (-9866500897/10000000000)) ∧ ((-814272689/5000000000) ≤ Real.sin (6769/2048) ∧ Real.sin (6769/2048) ≤ (-1628545377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4363124397/5000000000) ≤ Real.cos (5389/2048) ∧ Real.cos (5389/2048) ≤ (-8726248793/10000000000)) ∧ ((4883910523/10000000000) ≤ Real.sin (5389/2048) ∧ Real.sin (5389/2048) ≤ (1220977631/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9468055057/10000000000) ≤ Real.cos (671/2048) ∧ Real.cos (671/2048) ≤ (4734027529/5000000000)) ∧ ((1609031807/5000000000) ≤ Real.sin (671/2048) ∧ Real.sin (671/2048) ≤ (643612723/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1203722069/1250000000) ≤ Real.cos (6993/2048) ∧ Real.cos (6993/2048) ≤ (-9629776551/10000000000)) ∧ ((-2695812229/10000000000) ≤ Real.sin (6993/2048) ∧ Real.sin (6993/2048) ≤ (-673953057/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1881024229/2000000000) ≤ Real.cos (6079/1024) ∧ Real.cos (6079/1024) ≤ (4702560573/5000000000)) ∧ ((-3397601543/10000000000) ≤ Real.sin (6079/1024) ∧ Real.sin (6079/1024) ≤ (-1698800771/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-532997813/2500000000) ≤ Real.cos (3657/2048) ∧ Real.cos (3657/2048) ≤ (-2131991251/10000000000)) ∧ ((9770087681/10000000000) ≤ Real.sin (3657/2048) ∧ Real.sin (3657/2048) ≤ (4885043841/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-881758111/1000000000) ≤ Real.cos (465/128) ∧ Real.cos (465/128) ≤ (-8817581109/10000000000)) ∧ ((-1179254621/2500000000) ≤ Real.sin (465/128) ∧ Real.sin (465/128) ≤ (-4717018483/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5225321041/10000000000) ≤ Real.cos (10777/2048) ∧ Real.cos (10777/2048) ≤ (2612660521/5000000000)) ∧ ((-1705239221/2000000000) ≤ Real.sin (10777/2048) ∧ Real.sin (10777/2048) ≤ (-1065774513/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9062269977/10000000000) ≤ Real.cos (447/1024) ∧ Real.cos (447/1024) ≤ (4531134989/5000000000)) ∧ ((1056978679/2500000000) ≤ Real.sin (447/1024) ∧ Real.sin (447/1024) ≤ (4227914717/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-915242653/5000000000) ≤ Real.cos (1797/1024) ∧ Real.cos (1797/1024) ≤ (-366097061/2000000000)) ∧ ((4915519391/5000000000) ≤ Real.sin (1797/1024) ∧ Real.sin (1797/1024) ≤ (9831038783/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9832846011/10000000000) ≤ Real.cos (6059/2048) ∧ Real.cos (6059/2048) ≤ (-983284601/1000000000)) ∧ ((182075241/1000000000) ≤ Real.sin (6059/2048) ∧ Real.sin (6059/2048) ≤ (1820752411/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6023732727/10000000000) ≤ Real.cos (8327/2048) ∧ Real.cos (8327/2048) ≤ (-3011866363/5000000000)) ∧ ((-498884083/625000000) ≤ Real.sin (8327/2048) ∧ Real.sin (8327/2048) ≤ (-7982145327/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1849584681/5000000000) ≤ Real.cos (10427/2048) ∧ Real.cos (10427/2048) ≤ (3699169363/10000000000)) ∧ ((-9290648311/10000000000) ≤ Real.sin (10427/2048) ∧ Real.sin (10427/2048) ≤ (-929064831/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((2429661057/2500000000) ≤ Real.cos (12381/2048) ∧ Real.cos (12381/2048) ≤ (9718644229/10000000000)) ∧ ((-588852399/2500000000) ≤ Real.sin (12381/2048) ∧ Real.sin (12381/2048) ≤ (-471081919/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-9857611553/10000000000) ≤ Real.cos (1695/512) ∧ Real.cos (1695/512) ≤ (-308050361/312500000)) ∧ ((-1681515533/10000000000) ≤ Real.sin (1695/512) ∧ Real.sin (1695/512) ≤ (-420378883/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-8766487971/10000000000) ≤ Real.cos (2703/1024) ∧ Real.cos (2703/1024) ≤ (-876648797/1000000000)) ∧ ((962261683/2000000000) ≤ Real.sin (2703/1024) ∧ Real.sin (2703/1024) ≤ (37588347/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((9434560169/10000000000) ≤ Real.cos (173/512) ∧ Real.cos (173/512) ≤ (943456017/1000000000)) ∧ ((662995457/2000000000) ≤ Real.sin (173/512) ∧ Real.sin (173/512) ≤ (1657488643/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-239903801/250000000) ≤ Real.cos (3509/1024) ∧ Real.cos (3509/1024) ≤ (-9596152039/10000000000)) ∧ ((-1406579721/5000000000) ≤ Real.sin (3509/1024) ∧ Real.sin (3509/1024) ≤ (-2813159441/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((2362673073/2500000000) ≤ Real.cos (6093/1024) ∧ Real.cos (6093/1024) ≤ (9450692293/10000000000)) ∧ ((-3268702373/10000000000) ≤ Real.sin (6093/1024) ∧ Real.sin (6093/1024) ≤ (-817175593/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-874043309/1000000000) ≤ Real.cos (7473/2048) ∧ Real.cos (7473/2048) ≤ (-8740433089/10000000000)) ∧ ((-971696031/2000000000) ≤ Real.sin (7473/2048) ∧ Real.sin (7473/2048) ≤ (-2429240077/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((5366142653/10000000000) ≤ Real.cos (10811/2048) ∧ Real.cos (10811/2048) ≤ (2683071327/5000000000)) ∧ ((-4219138331/5000000000) ≤ Real.sin (10811/2048) ∧ Real.sin (10811/2048) ≤ (-8438276661/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((179731099/200000000) ≤ Real.cos (465/1024) ∧ Real.cos (465/1024) ≤ (8986554951/10000000000)) ∧ ((4386551051/10000000000) ≤ Real.sin (465/1024) ∧ Real.sin (465/1024) ≤ (1096637763/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-402514321/2000000000) ≤ Real.cos (227/128) ∧ Real.cos (227/128) ≤ (-503142901/2500000000)) ∧ ((9795384399/10000000000) ≤ Real.sin (227/128) ∧ Real.sin (227/128) ≤ (24488461/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-1973146727/2000000000) ≤ Real.cos (3049/1024) ∧ Real.cos (3049/1024) ≤ (-4932866817/5000000000)) ∧ ((102074189/625000000) ≤ Real.sin (3049/1024) ∧ Real.sin (3049/1024) ≤ (65327481/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-366668279/625000000) ≤ Real.cos (8367/2048) ∧ Real.cos (8367/2048) ≤ (-5866692463/10000000000)) ∧ ((-8098266453/10000000000) ≤ Real.sin (8367/2048) ∧ Real.sin (8367/2048) ≤ (-2024566613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((971102527/2500000000) ≤ Real.cos (2617/512) ∧ Real.cos (2617/512) ≤ (3884410109/10000000000)) ∧ ((-4607367961/5000000000) ≤ Real.sin (2617/512) ∧ Real.sin (2617/512) ≤ (-9214735921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((390596061/400000000) ≤ Real.cos (12423/2048) ∧ Real.cos (12423/2048) ≤ (4882450763/5000000000)) ∧ ((-1077810071/5000000000) ≤ Real.sin (12423/2048) ∧ Real.sin (12423/2048) ≤ (-2155620141/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((1559825991/2000000000) ≤ Real.cos (1385/2048) ∧ Real.cos (1385/2048) ≤ (1949782489/2500000000)) ∧ ((6258879447/10000000000) ≤ Real.sin (1385/2048) ∧ Real.sin (1385/2048) ≤ (782359931/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-9861687433/10000000000) ≤ Real.cos (6775/2048) ∧ Real.cos (6775/2048) ≤ (-1232710929/1250000000)) ∧ ((-103590257/625000000) ≤ Real.sin (6775/2048) ∧ Real.sin (6775/2048) ≤ (-1657444111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-1749051989/2000000000) ≤ Real.cos (5397/2048) ∧ Real.cos (5397/2048) ≤ (-1093157493/1250000000)) ∧ ((4849786439/10000000000) ≤ Real.sin (5397/2048) ∧ Real.sin (5397/2048) ≤ (121244661/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((9450634049/10000000000) ≤ Real.cos (341/1024) ∧ Real.cos (341/1024) ≤ (189012681/200000000)) ∧ ((1634435381/5000000000) ≤ Real.sin (341/1024) ∧ Real.sin (341/1024) ≤ (3268870763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-275436461/1250000000) ≤ Real.cos (459/256) ∧ Real.cos (459/256) ≤ (-2203491687/10000000000)) ∧ ((9754210597/10000000000) ≤ Real.sin (459/256) ∧ Real.sin (459/256) ≤ (4877105299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-548778793/625000000) ≤ Real.cos (233/64) ∧ Real.cos (233/64) ≤ (-8780460687/10000000000)) ∧ ((-149555037/312500000) ≤ Real.sin (233/64) ∧ Real.sin (233/64) ≤ (-4785761183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((2647957149/5000000000) ≤ Real.cos (5397/1024) ∧ Real.cos (5397/1024) ≤ (5295914299/10000000000)) ∧ ((-4241264309/5000000000) ≤ Real.sin (5397/1024) ∧ Real.sin (5397/1024) ≤ (-8482528617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((1128095129/1250000000) ≤ Real.cos (57/128) ∧ Real.cos (57/128) ≤ (9024761033/10000000000)) ∧ ((4307399251/10000000000) ≤ Real.sin (57/128) ∧ Real.sin (57/128) ≤ (1076849813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((-1921611151/10000000000) ≤ Real.cos (3613/2048) ∧ Real.cos (3613/2048) ≤ (-38432223/200000000)) ∧ ((9813633913/10000000000) ≤ Real.sin (3613/2048) ∧ Real.sin (3613/2048) ≤ (4906816957/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-197003153/200000000) ≤ Real.cos (6079/2048) ∧ Real.cos (6079/2048) ≤ (-9850157649/10000000000)) ∧ ((172464323/1000000000) ≤ Real.sin (6079/2048) ∧ Real.sin (6079/2048) ≤ (1724643231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-5945496097/10000000000) ≤ Real.cos (8347/2048) ∧ Real.cos (8347/2048) ≤ (-185796753/312500000)) ∧ ((-8040589293/10000000000) ≤ Real.sin (8347/2048) ∧ Real.sin (8347/2048) ≤ (-2010147323/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((3789720519/10000000000) ≤ Real.cos (10447/2048) ∧ Real.cos (10447/2048) ≤ (94743013/250000000)) ∧ ((-370163247/400000000) ≤ Real.sin (10447/2048) ∧ Real.sin (10447/2048) ≤ (-4627040587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((9742285037/10000000000) ≤ Real.cos (6201/1024) ∧ Real.cos (6201/1024) ≤ (4871142519/5000000000)) ∧ ((-2255633449/10000000000) ≤ Real.sin (6201/1024) ∧ Real.sin (6201/1024) ≤ (-281954181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((3932956367/5000000000) ≤ Real.cos (1363/2048) ∧ Real.cos (1363/2048) ≤ (1573182547/2000000000)) ∧ ((246989609/400000000) ≤ Real.sin (1363/2048) ∧ Real.sin (1363/2048) ≤ (3087370113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((331765049/5000000000) ≤ Real.cos (3081/2048) ∧ Real.cos (3081/2048) ≤ (663530099/10000000000)) ∧ ((4988981053/5000000000) ≤ Real.sin (3081/2048) ∧ Real.sin (3081/2048) ≤ (9977962107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-828557931/1250000000) ≤ Real.cos (4701/2048) ∧ Real.cos (4701/2048) ≤ (-6628463447/10000000000)) ∧ ((1497510899/2000000000) ≤ Real.sin (4701/2048) ∧ Real.sin (4701/2048) ≤ (116993039/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-9951885631/10000000000) ≤ Real.cos (6233/2048) ∧ Real.cos (6233/2048) ≤ (-995188563/1000000000)) ∧ ((489890903/5000000000) ≤ Real.sin (6233/2048) ∧ Real.sin (6233/2048) ≤ (979781807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (56677/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (56677/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19642751376323194309/2048000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (19642751376323194309/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462763/1048576) (3468693/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6769/2048) (2965/1048576) (by norm_num) hx2
  have hc2r : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232732063/1250000000) := cos_encl2 _ (6769/2048) (isub (-4935552923/5000000000) (-1232732063/1250000000) (imul_py (-4933250449/5000000000) (-2466615363/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1151237/2500000000) (1151237/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160063991/1000000000) := sin_encl2 _ (6769/2048) (iadd (-828222167/5000000000) (-160063991/1000000000) (imul_py (-814272689/5000000000) (-814269433/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-6974739/2500000000) (6974739/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4935552923/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232732063/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-828222167/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-160063991/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1698368469/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-135009023/200000000) := imul_px (-1698368469/2500000000) (-135009023/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-1139995001/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-547819851/5000000000) := imul_px (-1139995001/10000000000) (-547819851/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (801631531/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (64990977/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1139995001/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-547819851/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62266048684892856323/4096000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (62266048684892856323/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2754593/1048576) (2763743/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5389/2048) (4575/1048576) (by norm_num) hx3
  have hc3r : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-435242847/500000000) := cos_encl2 _ (5389/2048) (isub (-8747557589/10000000000) (-435242847/500000000) (imul_py (-4363124397/5000000000) (-1745233147/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4261759/2000000000) (4261759/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (615247959/1250000000) := sin_encl2 _ (5389/2048) (iadd (4845790889/10000000000) (615247959/1250000000) (imul_nn (4883864037/10000000000) (1220977631/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9518287/2500000000) (9518287/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8747557589/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-435242847/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4845790889/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (615247959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4838254723/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4773488139/10000000000) := imul_px (-4838254723/10000000000) (-4773488139/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (332161193/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (544467653/2000000000) := imul_nn (332161193/1250000000) (544467653/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1631728599/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1523939289/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1517294543/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1626698563/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3928550275262122403/204800000000000000) := imul_nn (19632007594986123717/1024000000000000000) (3928550275262122403/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (349123/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (671/2048) (5571/1048576) (by norm_num) hx4
  have hc4r : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2371288093/2500000000) := cos_encl2 _ (671/2048) (isub (1890164823/2000000000) (2371288093/2500000000) (imul_nn (9467921429/10000000000) (4734027529/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-8548657/5000000000) (8548657/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3268366631/10000000000) := sin_encl2 _ (671/2048) (iadd (3167715179/10000000000) (3268366631/10000000000) (imul_nn (643603639/2000000000) (643612723/2000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-6287877/1250000000) (6287877/1250000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1890164823/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2371288093/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167715179/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3268366631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1107026397/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2246293407/5000000000) := imul_nn (1107026397/2500000000) (2246293407/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (742103393/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (774021347/5000000000) := imul_nn (742103393/5000000000) (774021347/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2796376989/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (118745901/400000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3001501329/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3174741257/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9121811256307792823/409600000000000000) := imul_nn (45584109993844588941/2048000000000000000) (9121811256307792823/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786935/524288) (1793481/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6993/2048) (3273/524288) (by norm_num) hx5
  have hc5r : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9612759617/10000000000) := cos_encl2 _ (6993/2048) (isub (-120582573/125000000) (-9612759617/10000000000) (imul_py (-1203722069/1250000000) (-1925917781/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-2103661/1250000000) (2103661/1250000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2635643389/10000000000) := sin_encl2 _ (6993/2048) (iadd (-2755928537/10000000000) (-2635643389/10000000000) (imul_py (-2695812229/10000000000) (-2695759697/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-15029077/2500000000) (15029077/2500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-120582573/125000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9612759617/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2755928537/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2635643389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-40512233/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3986563549/10000000000) := imul_px (-40512233/100000000) (-3986563549/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-231477933/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-546521513/5000000000) := imul_px (-231477933/2000000000) (-546521513/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1254846311/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-127239503/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (115256979/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2081698231/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20310310287497783153/819200000000000000) := imul_nn (50748003446919748083/2048000000000000000) (20310310287497783153/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3108891/524288) (3116005/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6079/1024) (3557/524288) (by norm_num) hx6
  have hc6r : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9428171967/10000000000) := cos_encl2 _ (6079/1024) (isub (9381853871/10000000000) (9428171967/10000000000) (imul_nn (2351226173/2500000000) (4702560573/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-23050821/10000000000) (23050821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-833428719/2500000000) := sin_encl2 _ (6079/1024) (iadd (-692282003/2000000000) (-833428719/2500000000) (imul_py (-3397601543/10000000000) (-849380837/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-7976059/1250000000) (7976059/1250000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381853871/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9428171967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-692282003/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-833428719/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1760787789/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3588851491/10000000000) := imul_nn (1760787789/5000000000) (3588851491/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1317592269/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1251344249/10000000000) := imul_px (-1317592269/10000000000) (-1251344249/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2266729267/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2570935467/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (105303879/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (415176991/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27572087379514618527/1024000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (27572087379514618527/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (932267/524288) (940117/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3657/2048) (3925/524288) (by norm_num) hx7
  have hc7r : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1029394637/5000000000) := cos_encl2 _ (3657/2048) (isub (-551283371/2500000000) (-1029394637/5000000000) (imul_py (-532997813/2500000000) (-1065965753/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-9142779/1250000000) (9142779/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9786048501/10000000000) := sin_encl2 _ (3657/2048) (iadd (4876926539/5000000000) (9786048501/10000000000) (imul_nn (9769813897/10000000000) (4885043841/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-15960819/10000000000) (15960819/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-551283371/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1029394637/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4876926539/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9786048501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-193114277/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-355155659/5000000000) := imul_px (-193114277/2500000000) (-355155659/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (673043359/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1714023839/5000000000) := imul_nn (673043359/2000000000) (1714023839/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1494272159/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1860624149/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (389173619/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (212920083/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117856508257838564179/4096000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (117856508257838564179/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800877/1048576) (3817683/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (465/128) (8403/1048576) (by norm_num) hx8
  have hc8r : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4389748543/5000000000) := cos_encl2 _ (465/128) (isub (-8855382001/10000000000) (-4389748543/5000000000) (imul_py (-881758111/1000000000) (-8817297977/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-37800891/10000000000) (37800891/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4646205347/10000000000) := sin_encl2 _ (465/128) (iadd (-4787680157/10000000000) (-4646205347/10000000000) (imul_py (-1179254621/2500000000) (-235843351/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-70661673/10000000000) (70661673/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8855382001/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4389748543/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4787680157/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4646205347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2886593041/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-563147381/2000000000) := imul_px (-2886593041/10000000000) (-563147381/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-390160589/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-298023719/2000000000) := imul_px (-390160589/2500000000) (-298023719/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-696160441/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-238778189/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1165546917/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (553656613/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124532097369735440147/4096000000000000000) := imul_nn (15557997925966812183/512000000000000000) (124532097369735440147/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2754507/524288) (2763317/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10777/2048) (4405/524288) (by norm_num) hx9
  have hc9r : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (66211963/125000000) := cos_encl2 _ (10777/2048) (isub (5153500611/10000000000) (66211963/125000000) (imul_nn (5225136609/10000000000) (2612660521/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35817999/5000000000) (35817999/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8481992693/10000000000) := sin_encl2 _ (10777/2048) (iadd (-8570098577/10000000000) (-8481992693/10000000000) (imul_py (-1705239221/2000000000) (-1705179033/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5487809/1250000000) (5487809/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5153500611/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (66211963/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8570098577/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8481992693/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1549711127/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (324086057/2000000000) := imul_nn (1549711127/10000000000) (324086057/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-262174059/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1275311623/5000000000) := imul_px (-262174059/1000000000) (-1275311623/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (31478049/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (665317529/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-72661689/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (217659819/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65251807657837050513/2048000000000000000) := imul_nn (6521611758884385453/204800000000000000) (65251807657837050513/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (224255/524288) (233473/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (447/1024) (4609/524288) (by norm_num) hx10
  have hc10r : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099437449/10000000000) := cos_encl2 _ (447/1024) (isub (4512376167/5000000000) (9099437449/10000000000) (imul_nn (1812383961/2000000000) (4531134989/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-37167471/10000000000) (37167471/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (215379043/500000000) := sin_encl2 _ (447/1024) (iadd (4148085203/10000000000) (215379043/500000000) (imul_nn (2113875673/5000000000) (4227914717/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-79666143/10000000000) (79666143/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4512376167/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9099437449/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4148085203/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (215379043/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2561887479/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (262997909/1000000000) := imul_nn (2561887479/10000000000) (262997909/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (1177531211/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1245005271/10000000000) := imul_nn (1177531211/10000000000) (1245005271/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (679819431/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3295296619/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (177376891/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (146266509/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (135905510376443829051/4096000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (135905510376443829051/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1830425/1048576) (1849831/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1797/1024) (9703/1048576) (by norm_num) hx11
  have hc11r : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1739435399/10000000000) := cos_encl2 _ (1797/1024) (isub (-960728421/5000000000) (-1739435399/10000000000) (imul_py (-915242653/5000000000) (-366081387/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-5685721/625000000) (5685721/625000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9847977183/10000000000) := sin_encl2 _ (1797/1024) (iadd (9813679479/10000000000) (9847977183/10000000000) (imul_nn (9830617879/10000000000) (9831038783/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-21173/12500000) (21173/12500000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-960728421/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1739435399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9813679479/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9847977183/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-527539681/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-234350781/5000000000) := imul_px (-527539681/10000000000) (-234350781/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2644356271/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2703781123/10000000000) := imul_nn (2644356271/10000000000) (2703781123/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2191738043/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2826595057/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1765620363/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4166446213/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140837054190085088561/4096000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (140837054190085088561/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092109/1048576) (3112307/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6059/2048) (10099/1048576) (by norm_num) hx12
  have hc12r : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9814854013/10000000000) := cos_encl2 _ (6059/2048) (isub (-2462595491/2500000000) (-9814854013/10000000000) (imul_py (-9832846011/10000000000) (-4916194983/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-17535953/10000000000) (17535953/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (957727047/5000000000) := sin_encl2 _ (6059/2048) (iadd (1725966281/10000000000) (957727047/5000000000) (imul_nn (455166991/2500000000) (1820752411/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-94701683/10000000000) (94701683/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2462595491/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9814854013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1725966281/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (957727047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2580519667/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2521774839/10000000000) := imul_px (-2580519667/10000000000) (-2521774839/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (110865081/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (250897223/5000000000) := imul_nn (110865081/2500000000) (250897223/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-48597703/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (152410109/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (79494021/200000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4668240659/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14537363473289814511/409600000000000000) := imul_nn (72647060651356545477/2048000000000000000) (14537363473289814511/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253177/1048576) (4273671/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8327/2048) (10247/1048576) (by norm_num) hx13
  have hc13r : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2972720587/5000000000) := cos_encl2 _ (8327/2048) (isub (-1525434163/2500000000) (-2972720587/5000000000) (imul_py (-6023732727/10000000000) (-6023445099/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-3120157/400000000) (3120157/400000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396144923/500000000) := sin_encl2 _ (8327/2048) (iadd (-502563191/625000000) (-396144923/500000000) (imul_py (-498884083/625000000) (-1995441047/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-919777/156250000) (919777/156250000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1525434163/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2972720587/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-502563191/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-396144923/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1530976827/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-73108193/500000000) := imul_px (-1530976827/10000000000) (-73108193/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-252194627/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-974240217/5000000000) := imul_px (-252194627/1250000000) (-974240217/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1919758451/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-578671821/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (978572017/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (108790409/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18696731533831830863/512000000000000000) := imul_nn (934325259333329817/25600000000000000) (18696731533831830863/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1331993/262144) (1337319/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10427/2048) (2663/262144) (by norm_num) hx14
  have hc14r : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (151741951/400000000) := cos_encl2 _ (10427/2048) (isub (90114977/250000000) (151741951/400000000) (imul_nn (924744623/2500000000) (3699169363/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-23594853/2500000000) (23594853/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370103631/400000000) := sin_encl2 _ (10427/2048) (iadd (-9328226467/10000000000) (-370103631/400000000) (imul_py (-9290648311/10000000000) (-9290168931/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-9394539/2500000000) (9394539/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (90114977/250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (151741951/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9328226467/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-370103631/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (851271071/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (914558183/10000000000) := imul_nn (851271071/10000000000) (914558183/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-112443603/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1092557409/5000000000) := imul_px (-112443603/500000000) (-1092557409/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-53424369/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-242785459/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-145864013/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (534645407/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (599547504874689943/16000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (599547504874689943/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3164089/524288) (3174983/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12381/2048) (5447/524288) (by norm_num) hx15
  have hc15r : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1217889419/1250000000) := cos_encl2 _ (12381/2048) (isub (4846824299/5000000000) (1217889419/1250000000) (imul_nn (9718119721/10000000000) (9718644229/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-24471123/10000000000) (24471123/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563578073/2500000000) := sin_encl2 _ (12381/2048) (iadd (-2456379779/10000000000) (-563578073/2500000000) (imul_py (-588852399/2500000000) (-94211299/400000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-100970183/10000000000) (100970183/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4846824299/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1217889419/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456379779/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-563578073/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2204510229/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1131570141/5000000000) := imul_nn (2204510229/10000000000) (1131570141/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-570570277/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-102534241/2000000000) := imul_px (-570570277/10000000000) (-102534241/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1136022849/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2020354823/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-862298303/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (10987101/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-465628651/5000000000) (-514760353/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11931758037/10000000000) (30406051/1000000000) hT hI15 (by norm_num)
  have e3 := icmul (6613530687/2000000000) (3394710423/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (1262789881/625000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (33736404387/10000000000) := iadd (1262789881/625000000) (33736404387/10000000000) (iadd (-12863015339/10000000000) (-210699843/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7855365027/5000000000) (27955969313/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-5064367/5000000000) (127189/3200000) hM hI15 (by norm_num)
  have f3 := icmul (-1711710831/2000000000) (-307602723/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (2875416563/1250000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (18262326101/5000000000) := isub (2875416563/1250000000) (18262326101/5000000000) (isub (15313264429/10000000000) (27966098047/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-65197889/625000000) (-998918697/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-7895071189/10000000000) (-7090032489/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-8938237413/10000000000) (-4044475593/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (30487472273/10000000000) (15657715059/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (232304139/10000000000) (131498619/5000000000) hM hi15 (by norm_num)
  have hYI := isub (6044895007/2000000000) (31083125979/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-958595111669/5000000000) (-239377272427/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2160873413/2000000000) (1621541977/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-43388704227/1000000000) (-105541929131/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-185040731/2500000000) (-138477197/2500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-217313602597/5000000000) (-13210050791/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (2381833771/10000000000) (1467910787/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (98177467763/10000000000) (170920587/15625000) hw hi15 (by norm_num)
  have hZI := isub (-107007341909/10000000000) (-95241646189/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2729314763/1250000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (35857069621/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6867284281/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (20883294429/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2729314763/1250000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6867284281/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (69/128) (35/64) (56677/4096) (974257/4194304) (2729314763/1250000000) (6867284281/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (56677/4096) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56677/4096) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19642751376271618239/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (19642751376271618239/2048000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1734263/524288) (1737097/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1695/512) (1417/524288) (by norm_num) hx2
  have hc2r : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4926515447/5000000000) := cos_encl2 _ (1695/512) (isub (-9862156207/10000000000) (-4926515447/5000000000) (imul_py (-9857611553/10000000000) (-2464393887/2500000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-2272327/5000000000) (2272327/5000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-827433547/5000000000) := sin_encl2 _ (1695/512) (iadd (-1708157829/10000000000) (-827433547/5000000000) (imul_py (-1681515533/10000000000) (-168150939/1000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-3330287/1250000000) (3330287/1250000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9862156207/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4926515447/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1708157829/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-827433547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1696828643/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6744410011/10000000000) := imul_px (-1696828643/2500000000) (-6744410011/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-235117033/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-566379133/5000000000) := imul_px (-235117033/2000000000) (-566379133/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (803171357/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3255589989/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-235117033/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-566379133/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31133024342394823753/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (31133024342394823753/2048000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (172707/65536) (173277/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (2703/1024) (285/65536) (by norm_num) hx3
  have hc3r : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4372740937/5000000000) := cos_encl2 _ (2703/1024) (isub (-2196852793/2500000000) (-4372740937/5000000000) (imul_py (-8766487971/10000000000) (-350656203/400000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-20923201/10000000000) (20923201/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1212357931/2500000000) := sin_encl2 _ (2703/1024) (iadd (1193284903/2500000000) (1212357931/2500000000) (imul_nn (120281573/250000000) (37588347/78125000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-9530827/2500000000) (9530827/2500000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2196852793/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4372740937/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1193284903/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1212357931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4860297651/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4795765661/10000000000) := imul_px (-4860297651/10000000000) (-4795765661/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (654362429/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2682209943/10000000000) := imul_nn (654362429/2500000000) (2682209943/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1647612223/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-192521959/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1441864551/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1549451677/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39285502752569591283/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (39285502752569591283/2048000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (43577/131072) (44999/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (173/512) (711/131072) (by norm_num) hx4
  have hc4r : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9452542263/10000000000) := cos_encl2 _ (173/512) (isub (9416439269/10000000000) (9452542263/10000000000) (imul_nn (4717210681/5000000000) (943456017/1000000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-17982093/10000000000) (17982093/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1683077527/5000000000) := sin_encl2 _ (173/512) (iadd (652750149/2000000000) (1683077527/5000000000) (imul_nn (3314928513/10000000000) (1657488643/5000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-6397221/1250000000) (6397221/1250000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9416439269/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9452542263/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (652750149/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1683077527/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1102998713/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4477141227/10000000000) := imul_nn (1102998713/2500000000) (4477141227/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1529203457/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1594359607/10000000000) := imul_nn (1529203457/10000000000) (1594359607/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2764382629/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (587393111/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (371383501/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (785952821/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91218112562974606059/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (91218112562974606059/4096000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1793321/524288) (1799895/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3509/1024) (3287/524288) (by norm_num) hx5
  have hc5r : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2394581617/2500000000) := cos_encl2 _ (3509/1024) (isub (-9613789017/10000000000) (-2394581617/2500000000) (imul_py (-239903801/250000000) (-1919192689/2000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-17636977/10000000000) (17636977/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-275294151/1000000000) := sin_encl2 _ (3509/1024) (iadd (-574664417/2000000000) (-275294151/1000000000) (imul_py (-1406579721/5000000000) (-2813104153/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-60162643/10000000000) (60162643/10000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9613789017/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2394581617/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-574664417/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-275294151/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4037441429/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3972283577/10000000000) := imul_px (-4037441429/10000000000) (-3972283577/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-603345341/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1141688413/10000000000) := imul_px (-603345341/5000000000) (-1141688413/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-3182647/25000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-517659011/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (882188663/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2002122871/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101551551437385536917/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (101551551437385536917/4096000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6232003/1048576) (6246461/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6093/1024) (7229/1048576) (by norm_num) hx6
  have hc6r : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9473227093/10000000000) := cos_encl2 _ (6093/1024) (isub (4713966451/5000000000) (9473227093/10000000000) (imul_nn (4725233851/5000000000) (9450692293/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-56337/25000000) (56337/25000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-640694113/2000000000) := sin_encl2 _ (6093/1024) (iadd (-3333856501/10000000000) (-640694113/2000000000) (imul_py (-3268702373/10000000000) (-3268624693/10000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-4072133/625000000) (4072133/625000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4713966451/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9473227093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3333856501/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-640694113/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3538871817/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (360600181/1000000000) := imul_nn (3538871817/10000000000) (360600181/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1269038783/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-150306963/1250000000) := imul_px (-1269038783/10000000000) (-150306963/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2265813017/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (642670947/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (495338543/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (799667167/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110288349517955038583/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (110288349517955038583/4096000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1879811/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3687/2048) (7933/1048576) (by norm_num) hx7
  have hc7r : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1100568713/5000000000) := cos_encl2 _ (3687/2048) (isub (-2348545307/10000000000) (-1100568713/5000000000) (imul_py (-2274873919/10000000000) (-1137404407/5000000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-18417847/2500000000) (18417847/2500000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1951004163/2000000000) := sin_encl2 _ (3687/2048) (iadd (9720321023/10000000000) (1951004163/2000000000) (imul_nn (4868765789/5000000000) (486890513/500000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-3442111/2000000000) (3442111/2000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2348545307/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1100568713/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9720321023/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1951004163/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-164538839/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-759423437/10000000000) := imul_px (-164538839/2000000000) (-759423437/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3353647763/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (427147337/1250000000) := imul_nn (3353647763/10000000000) (427147337/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (721559411/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1811260351/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1924493153/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4216845863/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (117856508257735071977/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (117856508257735071977/4096000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3817673/1048576) (3834679/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7473/2048) (8503/1048576) (by norm_num) hx8
  have hc8r : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8700747847/10000000000) := cos_encl2 _ (7473/2048) (isub (-8779830957/10000000000) (-8700747847/10000000000) (imul_py (-874043309/1000000000) (-4370072857/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-39397867/10000000000) (39397867/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478744343/1000000000) := sin_encl2 _ (7473/2048) (iadd (-2464678569/5000000000) (-478744343/1000000000) (imul_py (-971696031/2000000000) (-4858320413/10000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-70876983/10000000000) (70876983/10000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8779830957/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8700747847/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2464678569/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-478744343/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-44718213/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2790480659/10000000000) := imul_px (-44718213/156250000) (-2790480659/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-401706217/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1535416097/10000000000) := imul_px (-401706217/2500000000) (-1535416097/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-141884681/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-244805077/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1121080719/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1340714883/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31133024342407972817/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (31133024342407972817/1024000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5526393/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10811/2048) (8839/1048576) (by norm_num) hx9
  have hc9r : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2718636669/5000000000) := cos_encl2 _ (10811/2048) (isub (2647410659/5000000000) (2718636669/5000000000) (imul_nn (2682976001/5000000000) (2683071327/5000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-17782671/2500000000) (17782671/2500000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1678548563/2000000000) := sin_encl2 _ (10811/2048) (iadd (-2120877677/2500000000) (-1678548563/2000000000) (imul_py (-4219138331/5000000000) (-8437976861/10000000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-22617023/5000000000) (22617023/5000000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2647410659/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2718636669/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2120877677/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1678548563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (159220773/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (831677727/5000000000) := imul_nn (159220773/1000000000) (831677727/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-81101621/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2523784881/10000000000) := imul_px (-81101621/312500000) (-2523784881/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4334023/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (342067573/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-176545217/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (31528977/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13050361531557049547/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (13050361531557049547/409600000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (466935/1048576) (485385/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (465/1024) (9225/1048576) (by norm_num) hx10
  have hc10r : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9025146273/10000000000) := cos_encl2 _ (465/1024) (isub (4473807927/5000000000) (9025146273/10000000000) (imul_nn (1123275897/1250000000) (8986554951/10000000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-19295661/5000000000) (19295661/5000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232805789/5000000000) := sin_encl2 _ (465/1024) (iadd (67301887/156250000) (2232805789/5000000000) (imul_nn (2193190647/5000000000) (1096637763/2500000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-39530263/5000000000) (39530263/5000000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4473807927/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9025146273/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (67301887/156250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232805789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2539990481/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2608506967/10000000000) := imul_nn (2539990481/10000000000) (2608506967/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (611366979/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (645340173/5000000000) := imul_nn (611366979/5000000000) (645340173/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2713351401/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3292642113/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (217410881/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1448325231/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (67952755188170083409/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (67952755188170083409/2048000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (462455/262144) (467337/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (227/128) (2441/262144) (by norm_num) hx11
  have hc11r : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-240159113/1250000000) := cos_encl2 _ (227/128) (isub (-525945763/2500000000) (-240159113/1250000000) (imul_py (-402514321/2000000000) (-2012484351/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-91211447/10000000000) (91211447/10000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1962824963/2000000000) := sin_encl2 _ (227/128) (iadd (4888109659/5000000000) (1962824963/2000000000) (imul_nn (9794959733/10000000000) (24488461/25000000) pt51.2 hd11.1 (by norm_num)) (imul_nx (-3748083/2000000000) (3748083/2000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-525945763/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-240159113/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4888109659/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1962824963/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-288798847/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-129424699/2500000000) := imul_px (-288798847/5000000000) (-129424699/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (823207/3125000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2694486891/10000000000) := imul_nn (823207/3125000) (2694486891/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2135753707/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2774943317/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (875976481/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2071406061/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (140837054189981369651/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (140837054189981369651/4096000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3112295/1048576) (3132057/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3049/1024) (9881/1048576) (by norm_num) hx12
  have hc12r : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4924952833/5000000000) := cos_encl2 _ (3049/1024) (isub (-395244943/400000000) (-4924952833/5000000000) (imul_py (-1973146727/2000000000) (-4932647803/5000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-769497/500000000) (769497/500000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (863077179/5000000000) := sin_encl2 _ (3049/1024) (iadd (1540147179/10000000000) (863077179/5000000000) (imul_nn (102069657/625000000) (65327481/400000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-92967333/10000000000) (92967333/10000000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-395244943/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4924952833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1540147179/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (863077179/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1294286547/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2530780819/10000000000) := imul_px (-1294286547/5000000000) (-2530780819/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (395716981/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (56525413/1250000000) := imul_nn (395716981/10000000000) (56525413/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-452819387/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (122081249/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (779924581/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2297507713/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145373634732794369523/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (145373634732794369523/4096000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1068415/262144) (1073537/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8367/2048) (2561/262144) (by norm_num) hx13
  have hc13r : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1446824243/2500000000) := cos_encl2 _ (8367/2048) (isub (-594580799/1000000000) (-1446824243/2500000000) (imul_py (-366668279/625000000) (-2933206249/5000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-39557763/5000000000) (39557763/5000000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1608113139/2000000000) := sin_encl2 _ (8367/2048) (iadd (-509723797/625000000) (-1608113139/2000000000) (imul_py (-8098266453/10000000000) (-4048939997/5000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-57314299/10000000000) (57314299/10000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-594580799/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1446824243/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-509723797/625000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1608113139/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-74592651/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-177908927/1250000000) := imul_px (-74592651/500000000) (-177908927/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-255787939/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1977418367/10000000000) := imul_px (-255787939/1250000000) (-1977418367/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1944672407/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-589554459/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1853319393/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2617597059/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1869673153381885183/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (1869673153381885183/51200000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5348915/1048576) (5370317/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (2617/512) (10701/1048576) (by norm_num) hx14
  have hc14r : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3978448967/10000000000) := cos_encl2 _ (2617/512) (isub (1895084487/5000000000) (3978448967/10000000000) (imul_nn (485525979/1250000000) (3884410109/10000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-47019429/5000000000) (47019429/5000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-73396917/80000000) := sin_encl2 _ (2617/512) (iadd (-2313594343/2500000000) (-73396917/80000000) (imul_py (-4607367961/5000000000) (-368570243/400000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-792829/200000000) (792829/200000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1895084487/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3978448967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2313594343/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-73396917/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (447547859/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (479567191/5000000000) := imul_nn (447547859/5000000000) (479567191/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-139441771/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-8463671/39062500) := imul_px (-139441771/625000000) (-8463671/39062500) hp14 hs14 (by norm_num)
  have hS14 : (-1049576689/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-27496817/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-377748943/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (450897283/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153484161247816736467/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (153484161247816736467/4096000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6349695/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12423/2048) (10881/1048576) (by norm_num) hx15
  have hc15r : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893635123/5000000000) := cos_encl2 _ (12423/2048) (isub (9742007059/10000000000) (4893635123/5000000000) (imul_nn (9764375779/10000000000) (4882450763/5000000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-279609/125000000) (279609/125000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054174379/10000000000) := sin_encl2 _ (12423/2048) (iadd (-564237461/2500000000) (-2054174379/10000000000) (imul_py (-1077810071/5000000000) (-2155504081/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_px (-50664851/5000000000) (50664851/5000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9742007059/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4893635123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-564237461/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054174379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1107753907/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2273396623/10000000000) := imul_nn (1107753907/5000000000) (2273396623/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-524246499/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-5839453/125000000) := imul_px (-524246499/10000000000) (-5839453/125000000) hp15 hs15 (by norm_num)
  have hS15 : (9327449/80000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2053422087/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-450997721/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-16258957/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (78571005505165424017/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (78571005505165424017/2048000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (348983/524288) (360137/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1385/2048) (5577/524288) (by norm_num) hx16
  have hc16r : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (786570743/1000000000) := cos_encl2 _ (1385/2048) (isub (3866055619/5000000000) (786570743/1000000000) (imul_nn (974836089/1250000000) (1949782489/2500000000) pt56.1 hd16.1 (by norm_num)) (imul_px (-33288737/5000000000) (33288737/5000000000) pt56.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585460251/2500000000) := sin_encl2 _ (1385/2048) (iadd (6175563789/10000000000) (1585460251/2500000000) (imul_nn (1251705069/2000000000) (782359931/1250000000) pt56.2 hd16.1 (by norm_num)) (imul_px (-20740389/2500000000) (20740389/2500000000) pt56.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3866055619/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (786570743/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6175563789/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1585460251/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (848720437/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (176458313/1000000000) := imul_nn (848720437/5000000000) (176458313/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (13557299/100000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (142272081/1000000000) := imul_nn (13557299/100000000) (142272081/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2863371999/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3818005217/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (226867229/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1406461853/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-87993089/500000000) (-1297465437/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (6278395477/10000000000) (608502493/312500000) hT hI16 (by norm_num)
  have e3 := icmul (848720437/312500000) (176458313/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (31677587681/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (46407944419/10000000000) := iadd (31677587681/10000000000) (46407944419/10000000000) (iadd (4518533697/10000000000) (18174614339/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2476308209/625000000) (13214809561/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-648291011/10000000000) (-102799213/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (13557299/6250000) (142272081/62500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1706299681/1000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (6363170171/2000000000) := isub (1706299681/1000000000) (6363170171/2000000000) (isub (3982652977/1000000000) (10701505851/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-813362537/10000000000) (-6009007/78125000) hM hr16 (by norm_num)
  have u2 := imul_nn (18759449107/10000000000) (1969718059/1000000000) hT hi16 (by norm_num)
  have hY := iadd (1794608657/1000000000) (9464013847/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23487757913/10000000000) (6107542733/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-327892687/5000000000) (-61431511/1000000000) hM hi16 (by norm_num)
  have hYI := isub (24102073023/10000000000) (12542978153/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959642643929/5000000000) (-59909753073/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (5405139923/5000000000) (12979431153/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-169336922031/5000000000) (-13016737743/400000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1465581961/10000000000) (1846610681/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-337208262101/10000000000) (-161785916447/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (917490543/5000000000) (91613141/400000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-273060711937/10000000000) (-32488577417/1250000000) hw hi16 (by norm_num)
  have hZI := isub (130871800211/5000000000) (137675520231/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10228640401/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (8937407793/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (235330663/400000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (21198934347/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10228640401/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (235330663/400000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (69/128) (35/64) (14177/1024) (940945/4194304) (10228640401/5000000000) (235330663/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-845983003/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-671981873/1000000000) := imul_px (-845983003/1250000000) (-671981873/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1098420107/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-254979129/2500000000) := imul_px (-1098420107/10000000000) (-254979129/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (404016997/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (328018127/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1098420107/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-254979129/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt62.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1193417253/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2343715373/5000000000) := imul_px (-1193417253/2500000000) (-2343715373/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (535191263/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2778334939/10000000000) := imul_nn (535191263/2000000000) (2778334939/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-385383259/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-351812369/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (98596013/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1758418423/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4395727033/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4474547699/10000000000) := imul_nn (4395727033/10000000000) (4474547699/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1375652133/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (148588837/1000000000) := imul_nn (1375652133/10000000000) (148588837/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2854193997/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3067298223/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2953188341/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3244306793/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt68.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt68.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt68.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt68.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4026536103/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-790105687/2000000000) := imul_px (-4026536103/10000000000) (-790105687/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-546575561/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-981763027/10000000000) := imul_px (-546575561/5000000000) (-981763027/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-586171053/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-220807553/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1860037219/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1131271883/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt71.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1718072339/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3521919199/10000000000) := imul_nn (1718072339/5000000000) (3521919199/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-87222309/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-640579059/5000000000) := imul_px (-87222309/625000000) (-640579059/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (565950643/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2638688987/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18579211/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (61336603/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-355606603/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-150537691/2500000000) := imul_px (-355606603/5000000000) (-150537691/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1662559719/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (679182119/2000000000) := imul_nn (1662559719/5000000000) (679182119/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (776294683/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2036538223/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3789599713/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4377296243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt77.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-577087827/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-87303367/312500000) := imul_px (-577087827/2000000000) (-87303367/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-1491290441/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1378238103/10000000000) := imul_px (-1491290441/10000000000) (-1378238103/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1332849769/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-757169521/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (287288659/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (149952907/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (17980937/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1550371681/10000000000) := imul_nn (17980937/125000000) (1550371681/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1313688003/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-79153189/312500000) := imul_px (-1313688003/5000000000) (-79153189/312500000) hp9 hs9 (by norm_num)
  have hS9 : (105625191/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (9915027/125000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-164533367/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (116539023/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp84 rp85 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (317040181/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2622703897/10000000000) := imul_nn (317040181/1250000000) (2622703897/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1067802601/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1179087879/10000000000) := imul_nn (1067802601/10000000000) (1179087879/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2641946639/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3415906057/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (738735867/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1645243971/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-235374941/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-366106841/10000000000) := imul_px (-235374941/5000000000) (-366106841/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2603894641/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2669066637/10000000000) := imul_nn (2603894641/10000000000) (2669066637/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2171196757/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (190612451/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (835657627/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (269644413/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-252260749/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2453645859/10000000000) := imul_px (-252260749/1000000000) (-2453645859/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (480760859/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (585596033/10000000000) := imul_nn (480760859/10000000000) (585596033/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-351410733/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (596153357/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3823391367/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4899906641/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp93 rp94 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1576005741/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1470505721/10000000000) := imul_px (-1576005741/10000000000) (-1470505721/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-121815911/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-925372233/5000000000) := imul_px (-121815911/625000000) (-925372233/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-963708237/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-218588091/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1874336791/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (121966487/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp96 rp97 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt95.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (746410543/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (425731019/5000000000) := imul_nn (746410543/10000000000) (425731019/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-55894501/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2157901521/10000000000) := imul_px (-55894501/250000000) (-2157901521/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1181005931/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-11445163/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-361443249/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (445630327/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp99 rp100 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt98.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt98.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1067055497/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1102569989/5000000000) := imul_nn (1067055497/5000000000) (1102569989/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-129735941/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-546287281/10000000000) := imul_px (-129735941/2000000000) (-546287281/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (953105063/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (545562413/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-505061477/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (344973373/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp102 rp103 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (858559891/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1809280807/10000000000) := imul_nn (858559891/5000000000) (1809280807/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1217271473/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (659757429/5000000000) := imul_nn (1217271473/10000000000) (659757429/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (534044969/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3991530459/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (207148519/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1664488231/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (5009829495625741787/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (5009829495625741787/128000000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1509715/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (22701/1048576) (by norm_num) hx17
  have hc17r : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306726349/10000000000) := cos_encl2 _ (2993/2048) (isub (175214087/2000000000) (1306726349/10000000000) (imul_nn (1091270493/10000000000) (1091526291/10000000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-107600029/5000000000) (107600029/5000000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981940431/5000000000) := sin_encl2 _ (2993/2048) (iadd (1982857939/2000000000) (4981940431/5000000000) (imul_nn (4968960271/5000000000) (1988050003/2000000000) pt104.2 hd17.1 (by norm_num)) (imul_px (-23630847/10000000000) (23630847/10000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1306726349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4981940431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (90990077/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (34689119/1250000000) := imul_nn (90990077/5000000000) (34689119/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (128714249/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2116055889/10000000000) := imul_nn (128714249/625000000) (2116055889/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2852204999/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4269043411/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2266576503/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (94513603/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-241801287/1250000000) (-635061269/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (15655757427/5000000000) (26141687283/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (1546831309/5000000000) (589715023/1250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (4058845897/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (13932743053/2500000000) := iadd (4058845897/1250000000) (13932743053/2500000000) (iadd (14688552279/5000000000) (12753313007/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39401652261/10000000000) (295195597/50000000) hT hS17 (by norm_num)
  have f2 := imul_py (-342611811/2000000000) (-15770857/156250000) hM hI17 (by norm_num)
  have f3 := icmul (2188142233/625000000) (35972950113/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1109509249/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (25741902727/10000000000) := isub (1109509249/2500000000) (25741902727/10000000000) (isub (40410987109/10000000000) (12150435691/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-125748057/10000000000) (-81038037/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (28449871349/10000000000) (3658023129/1250000000) hT hi17 (by norm_num)
  have hY := iadd (7081030823/2500000000) (5836629399/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2513956307/10000000000) (3837890303/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-38353513/400000000) (-3582379/39062500) hM hi17 (by norm_num)
  have hYI := isub (3431045331/10000000000) (74948877/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1915088980199/10000000000) (-955413227081/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237762451/2500000000) (3781528473/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-6643274953/1250000000) (-34773249239/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1333587719/5000000000) (1600385119/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-25239512093/5000000000) (-31572479001/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (235683403/10000000000) (104942313/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-405243531451/10000000000) (-196760473613/5000000000) hw hi17 (by norm_num)
  have hZI := isub (393756630629/10000000000) (405663300703/10000000000) g3 g4 (by norm_num)
  have hPR2 : (17631747481/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (41414143513/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3969852493/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13007462827/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17631747481/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3969852493/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (28323/2048) (1781511/8388608) (17631747481/10000000000) (3969852493/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6731313873/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6683527479/10000000000) := imul_px (-6731313873/10000000000) (-6683527479/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1092488041/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-40576333/400000000) := imul_px (-1092488041/10000000000) (-40576333/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3268686127/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3316472521/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1092488041/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-40576333/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt62.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-946574479/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-232368557/500000000) := imul_px (-946574479/2000000000) (-232368557/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1326543561/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (6886477/25000000) := imul_nn (1326543561/5000000000) (6886477/25000000) hp3 hs3 (by norm_num)
  have hS3 : (-366046567/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1330898619/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1560599081/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (69607299/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (869675217/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4426348367/10000000000) := imul_nn (869675217/2000000000) (4426348367/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1360833553/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (293976509/2000000000) := imul_nn (1360833553/10000000000) (293976509/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2884189817/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (773862437/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1460716317/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (160503251/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt68.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt68.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt68.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt68.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-795244963/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3901166091/10000000000) := imul_px (-795244963/2000000000) (-3901166091/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-43179691/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-30296743/312500000) := imul_px (-43179691/400000000) (-30296743/312500000) hp5 hs5 (by norm_num)
  have hS5 : (-546017499/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-805716343/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1841940359/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (560142311/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt71.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (677676063/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3472962471/10000000000) := imul_nn (677676063/2000000000) (3472962471/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-137615789/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-315837323/2500000000) := imul_px (-137615789/1000000000) (-315837323/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2296345317/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (166702883/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (465782469/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (61076247/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-700482801/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-148266467/2500000000) := imul_px (-700482801/10000000000) (-148266467/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3274951991/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (334467491/1000000000) := imul_nn (3274951991/10000000000) (334467491/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (398965629/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (103709013/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (187036723/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2160947431/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt77.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-567788461/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2748688941/10000000000) := imul_px (-567788461/2000000000) (-2748688941/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-73362967/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1356028683/10000000000) := imul_px (-73362967/500000000) (-1356028683/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1243079789/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-674508681/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (28418439/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2965866179/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (552341/3906250) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1523985399/10000000000) := imul_nn (552341/3906250) (1523985399/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-645664959/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-124489677/500000000) := imul_px (-645664959/2500000000) (-124489677/500000000) hp9 hs9 (by norm_num)
  have hS9 : (170913171/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (424738359/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-77296179/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (476072639/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2491103367/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1287973119/5000000000) := imul_nn (2491103367/10000000000) (1287973119/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (262191397/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (579033529/5000000000) := imul_nn (262191397/2500000000) (579033529/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1331008269/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (856355739/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (92447609/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1634139697/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-14437911/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-44914033/1250000000) := imul_px (-14437911/312500000) (-44914033/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2555568959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2619530963/10000000000) := imul_nn (2555568959/10000000000) (2619530963/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1100001693/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (766527673/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3295149831/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (212683533/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2474107591/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1203236057/5000000000) := imul_px (-2474107591/10000000000) (-1203236057/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (471517761/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (287168653/5000000000) := imul_nn (471517761/10000000000) (287168653/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-54820841/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (329819289/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (470833449/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2414003983/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1544739099/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-288266417/2000000000) := imul_px (-1544739099/10000000000) (-288266417/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-477596739/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1814027203/10000000000) := imul_px (-477596739/2500000000) (-1814027203/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-227355413/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-781693507/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (464070159/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3013980763/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp131 rp132 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt95.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (182794713/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (834086827/10000000000) := imul_nn (182794713/2500000000) (834086827/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2190155987/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1056933059/5000000000) := imul_px (-2190155987/10000000000) (-1056933059/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-271916113/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1309833/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-333875351/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (180022929/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt98.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt98.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1044717289/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1079488369/5000000000) := imul_nn (1044717289/5000000000) (1079488369/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-635099997/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-534851063/10000000000) := imul_px (-635099997/10000000000) (-534851063/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (500885063/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1105685029/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-242243837/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (182631791/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp135 rp136 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1680325749/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (221313949/1250000000) := imul_nn (1680325749/10000000000) (221313949/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1191188071/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1291240333/10000000000) := imul_nn (1191188071/10000000000) (1291240333/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (21456767/80000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (79637633/200000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (222212723/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (331300783/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp137 rp138 h1 h2
  have hx17r : (5009829495625741787/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (5009829495625741787/128000000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1509715/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (22701/1048576) (by norm_num) hx17
  have hc17r : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306726349/10000000000) := cos_encl2 _ (2993/2048) (isub (175214087/2000000000) (1306726349/10000000000) (imul_nn (1091270493/10000000000) (1091526291/10000000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-107600029/5000000000) (107600029/5000000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981940431/5000000000) := sin_encl2 _ (2993/2048) (iadd (1982857939/2000000000) (4981940431/5000000000) (imul_nn (4968960271/5000000000) (1988050003/2000000000) pt104.2 hd17.1 (by norm_num)) (imul_px (-23630847/10000000000) (23630847/10000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1306726349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4981940431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (177996401/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (271437769/10000000000) := imul_nn (177996401/10000000000) (271437769/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (402868951/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (206973219/1000000000) := imul_nn (402868951/2000000000) (206973219/1000000000) hp17 hs17 (by norm_num)
  have hS17 : (715023069/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4253319419/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1118278739/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (745247221/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-118378519/625000000) (-125129037/1000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (30896818441/10000000000) (25766158497/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (3025938817/10000000000) (4614442073/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (16014350477/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (54895468697/10000000000) := iadd (16014350477/5000000000) (54895468697/10000000000) (iadd (29002762137/10000000000) (785641041/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39510610679/10000000000) (183817697/31250000) hT hS17 (by norm_num)
  have f2 := imul_py (-414834879/2500000000) (-122311737/1250000000) hM hI17 (by norm_num)
  have f3 := icmul (6848772167/2000000000) (3518544723/1000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1060731469/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (26237141721/10000000000) := isub (1060731469/2000000000) (26237141721/10000000000) (isub (1619564183/400000000) (15120250639/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-15109329/1250000000) (-3114937/400000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5565414239/2000000000) (1144941891/400000000) hT hi17 (by norm_num)
  have hY := iadd (27706196563/10000000000) (570913477/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1229461469/5000000000) (1876936507/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-57604851/625000000) (-88127583/1000000000) hM hi17 (by norm_num)
  have hYI := isub (208762423/625000000) (467555063/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1915080435277/10000000000) (-47770447731/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (3021911621/2000000000) (3457397461/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-51982516081/10000000000) (-34011871081/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3043585911/10000000000) (357794341/1000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-4893893017/1000000000) (-30433927671/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (33618087/1250000000) (469234127/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-198185181167/5000000000) (-384904603323/10000000000) hw hi17 (by norm_num)
  have hZI := isub (385173548019/10000000000) (396839596461/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1094747957/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (40893184497/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4853987657/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (26512334477/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1094747957/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4853987657/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (28323/2048) (1742511/8388608) (1094747957/625000000) (4853987657/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt139.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt139.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt139.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt139.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1689102317/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1676936419/2500000000) := imul_px (-1689102317/2500000000) (-1676936419/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1170644243/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-546226311/5000000000) := imul_px (-1170644243/10000000000) (-546226311/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (810897683/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (823063581/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1170644243/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-546226311/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt140.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt140.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt140.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt140.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-963578963/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4732435049/10000000000) := imul_px (-963578963/2000000000) (-4732435049/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (81152631/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (674900161/2500000000) := imul_nn (81152631/312500000) (674900161/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1574304083/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-57607229/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1426239949/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (803574011/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt141.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt141.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt141.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt141.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1090970251/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4444383023/10000000000) := imul_nn (1090970251/2500000000) (4444383023/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1468218283/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (197364049/1250000000) := imul_nn (1468218283/10000000000) (197364049/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2789576921/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1502101149/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (361807279/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1593030207/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt142.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1000251163/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3923062557/10000000000) := imul_px (-1000251163/2500000000) (-3923062557/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1190282843/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1078736439/10000000000) := imul_px (-1190282843/10000000000) (-1078736439/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1211427731/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-918860259/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1704175389/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (84292959/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3472624351/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (444498451/1250000000) := imul_nn (3472624351/10000000000) (444498451/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-649680801/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-237225493/2000000000) := imul_px (-649680801/5000000000) (-237225493/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (113059831/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2637127349/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (404813787/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (92119651/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-162069071/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-699329703/10000000000) := imul_px (-162069071/2000000000) (-699329703/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3303049311/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3376662757/10000000000) := imul_nn (3303049311/10000000000) (3376662757/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (290170253/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (968898823/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1853931549/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4297859267/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt145.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt145.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt145.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt145.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2840512617/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2746245557/10000000000) := imul_px (-2840512617/10000000000) (-2746245557/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-789881159/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-366447567/2500000000) := imul_px (-789881159/5000000000) (-366447567/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-173707669/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-808447911/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (106405039/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2832068999/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt146.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt146.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt146.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt146.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (152326429/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1635213433/10000000000) := imul_nn (152326429/1000000000) (1635213433/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-515486117/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2480830649/10000000000) := imul_px (-515486117/2000000000) (-2480830649/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (66801469/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (413382761/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-89865961/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7024767/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp84 rp85 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt147.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt147.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt147.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt147.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2494894033/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2583212673/10000000000) := imul_nn (2494894033/10000000000) (2583212673/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (578450749/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1267426753/10000000000) := imul_nn (578450749/5000000000) (1267426753/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2628496971/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (681995639/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (707571693/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1618665103/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt148.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt148.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt148.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt148.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-565872023/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-460907063/10000000000) := imul_px (-565872023/10000000000) (-460907063/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2585597967/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2653761777/10000000000) := imul_nn (2585597967/10000000000) (2653761777/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (515656237/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (737267783/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (164658483/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (6675667/15625000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt149.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt149.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt149.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt149.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-253924669/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-309188089/1250000000) := imul_px (-253924669/1000000000) (-309188089/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (387479517/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (245543239/5000000000) := imul_nn (387479517/10000000000) (245543239/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-238310871/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (23778321/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3680649177/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2381756679/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp93 rp94 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt150.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt150.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt150.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt150.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-93786257/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-348814907/2500000000) := imul_px (-93786257/625000000) (-348814907/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-501455401/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-238749567/1250000000) := imul_px (-501455401/2500000000) (-238749567/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-988600927/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-114961651/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1674827573/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1426758411/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp96 rp97 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt151.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt151.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt151.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt151.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (104207571/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (23469357/250000000) := imul_nn (104207571/1250000000) (23469357/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-440679931/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2122875577/10000000000) := imul_px (-440679931/2000000000) (-2122875577/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-571770643/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1192567/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-264286041/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (146128249/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp99 rp100 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt152.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (13489789/62500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (278269623/1250000000) := imul_nn (13489789/62500000) (278269623/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-139670369/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-457373827/10000000000) := imul_px (-139670369/2500000000) (-457373827/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (507412477/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (280654757/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-543626779/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (136633709/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp102 rp103 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt153.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt153.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt153.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt153.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (830722149/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (877710807/5000000000) := imul_nn (830722149/5000000000) (877710807/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (645274359/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1391990149/10000000000) := imul_nn (645274359/5000000000) (1391990149/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (669067313/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (400065967/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (5082379/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1665257567/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (20061275385919395537/512000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (777429/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3081/2048) (11307/524288) (by norm_num) hx17
  have hc17r : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (219679683/2500000000) := cos_encl2 _ (3081/2048) (isub (224093579/5000000000) (219679683/2500000000) (imul_nn (663375791/10000000000) (663530099/10000000000) pt154.1 hd17.1 (by norm_num)) (imul_px (-215188633/10000000000) (215188633/10000000000) pt154.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992272057/10000000000) := sin_encl2 _ (3081/2048) (iadd (4980665867/5000000000) (9992272057/10000000000) (imul_nn (2493910421/2500000000) (9977962107/10000000000) pt154.2 hd17.1 (by norm_num)) (imul_px (-286199/200000000) (286199/200000000) pt154.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (219679683/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992272057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (9309887/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (46653959/2500000000) := imul_nn (9309887/1000000000) (46653959/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2069199707/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2122085403/10000000000) := imul_nn (2069199707/10000000000) (2122085403/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1384684061/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2093637753/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2272494867/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (378734297/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp156 rp157 h1 h2
  have hx18r : (10232999912358303669/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2048840020585330981/51200000000000000) := imul_nn (10232999912358303669/256000000000000000) (2048840020585330981/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (595989/262144) (607467/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4701/2048) (5739/262144) (by norm_num) hx18
  have hc18r : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1292590669/2000000000) := cos_encl2 _ (4701/2048) (isub (-1698096273/2500000000) (-1292590669/2000000000) (imul_py (-828557931/1250000000) (-6626874989/10000000000) pt155.1 hd18.1 (by norm_num)) (imul_px (-40980411/2500000000) (40980411/2500000000) pt155.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238520889/312500000) := sin_encl2 _ (4701/2048) (iadd (7340646211/10000000000) (238520889/312500000) (imul_nn (7485760163/10000000000) (116993039/156250000) pt155.2 hd18.1 (by norm_num)) (imul_nx (-4534811/312500000) (4534811/312500000) pt155.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1292590669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (238520889/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-699061719/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-325152247/2500000000) := imul_px (-699061719/5000000000) (-325152247/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1477236479/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (98192797/625000000) := imul_nn (1477236479/10000000000) (98192797/625000000) hp18 hs18 (by norm_num)
  have hS18 : (342811171/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1443333259/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1874865673/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2679213861/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp159 rp160 h1 h2
  have hx19r : (83395345206904428177/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5217913925956915309/128000000000000000) := imul_nn (83395345206904428177/2048000000000000000) (5217913925956915309/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (395977/131072) (401847/131072) hx19r (by norm_num)
  have hd19 := dtrig _ (6233/2048) (2935/131072) (by norm_num) hx19
  have hc19r : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927451081/10000000000) := cos_encl2 _ (6233/2048) (isub (-9973825173/10000000000) (-9927451081/10000000000) (imul_py (-9951885631/10000000000) (-9949390623/10000000000) pt158.1 hd19.1 (by norm_num)) (imul_px (-10969771/5000000000) (10969771/5000000000) pt158.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202627147/10000000000) := sin_encl2 _ (6233/2048) (iadd (756690827/10000000000) (1202627147/10000000000) (imul_nn (979536167/10000000000) (979781807/10000000000) pt158.2 hd19.1 (by norm_num)) (imul_nx (-11142267/500000000) (11142267/500000000) pt158.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9927451081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1202627147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1993166937/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-969390661/5000000000) := imul_px (-1993166937/10000000000) (-969390661/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (147777917/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (120166367/5000000000) := imul_nn (147777917/10000000000) (120166367/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-621922253/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (236971299/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3897509263/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (699845057/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-5368881/125000000) (281808521/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (53900954519/10000000000) (77513307603/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-37870171803/10000000000) (-18418422559/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3900318059/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (20479135503/5000000000) := iadd (3900318059/2500000000) (20479135503/5000000000) (iadd (53471444039/10000000000) (19448779031/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-538146471/625000000) (1640401419/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-634234583/2500000000) (-1735609593/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (2807780423/10000000000) (2283160973/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-11441055889/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (12852369261/10000000000) := isub (-11441055889/10000000000) (12852369261/10000000000) (isub (-6874733943/10000000000) (3915037421/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (863363557/10000000000) (903153769/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (102185399/500000000) (3327340987/10000000000) hT hi19 (by norm_num)
  have hY := iadd (2907071537/10000000000) (1057623689/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-27594851237/10000000000) (-26812550479/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-108900771/10000000000) (-65807353/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-6882260971/2500000000) (-6675912427/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1919277963639/10000000000) (-1915010855197/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6482620239/5000000000) (7571334839/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (92819681937/2500000000) (95636034501/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (191597623/10000000000) (363927921/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (371470325371/10000000000) (15316322637/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-603637371/2000000000) (-2513676607/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-46126532031/10000000000) (-28299631521/10000000000) hw hi19 (by norm_num)
  have hZI := isub (12640722333/5000000000) (340725433/78125000) g3 g4 (by norm_num)
  have hPR2 : (15115280671/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2059207829/500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1010826247/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (26808175657/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15115280671/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1010826247/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (35/64) (71/128) (14177/1024) (3352755/16777216) (15115280671/10000000000) (1010826247/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp107 rp108 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt139.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt139.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt139.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt139.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3359960489/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1667879907/2500000000) := imul_px (-3359960489/5000000000) (-1667879907/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1164322127/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-108655269/1000000000) := imul_px (-1164322127/10000000000) (-108655269/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (1640039511/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (832120093/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1164322127/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-108655269/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp109 rp110 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt140.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt140.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt140.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt140.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4776720237/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4691990829/10000000000) := imul_px (-4776720237/10000000000) (-4691990829/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2574690763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2676529381/10000000000) := imul_nn (2574690763/10000000000) (2676529381/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-299328243/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1363510457/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (352592159/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1589976691/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp111 rp112 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt141.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt141.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt141.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt141.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4316873103/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2198254311/5000000000) := imul_nn (4316873103/10000000000) (2198254311/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1452402577/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1561904523/10000000000) := imul_nn (1452402577/10000000000) (1561904523/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (176264493/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (606599633/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2862771213/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1575940607/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp113 rp114 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt142.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1975506189/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3874043403/10000000000) := imul_px (-1975506189/5000000000) (-3874043403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-587705171/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1065257493/10000000000) := imul_px (-587705171/5000000000) (-1065257493/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-113078049/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-420522619/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1687360871/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2086623721/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp115 rp116 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt143.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt143.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt143.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt143.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (34243529/100000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3506557309/10000000000) := imul_nn (34243529/100000000) (3506557309/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-32032493/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1169639619/10000000000) := imul_px (-32032493/250000000) (-1169639619/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (229357241/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2665512071/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (406061151/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (458492051/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp117 rp118 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt144.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt144.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt144.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt144.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-798119297/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-172194657/2500000000) := imul_px (-798119297/10000000000) (-172194657/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (650642969/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3325717473/10000000000) := imul_nn (650642969/2000000000) (3325717473/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1495453113/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1976733443/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (914818999/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (169708063/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt145.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt145.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt145.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt145.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2794739747/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2701991577/10000000000) := imul_px (-2794739747/10000000000) (-2701991577/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-310861111/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-144217/1000000) := imul_px (-310861111/2000000000) (-144217/1000000) hp8 hs8 (by norm_num)
  have hS8 : (-649643317/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-362629067/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2104970441/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (112021263/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp121 rp122 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt146.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt146.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt146.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt146.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (187167403/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (803691601/5000000000) := imul_nn (187167403/1250000000) (803691601/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2533564453/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1219304183/5000000000) := imul_px (-2533564453/10000000000) (-1219304183/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (19805259/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (220531267/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-107148503/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (361923209/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp123 rp124 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt147.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt147.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt147.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt147.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2450414529/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (507431813/2000000000) := imul_nn (2450414529/10000000000) (507431813/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1136276011/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1244831023/10000000000) := imul_nn (1136276011/10000000000) (1244831023/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2648467119/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3419284133/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (707681999/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (200844279/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp125 rp126 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt148.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt148.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt148.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt148.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-111073981/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-452353089/10000000000) := imul_px (-111073981/2000000000) (-452353089/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2537611853/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (651127537/2500000000) := imul_nn (2537611853/10000000000) (651127537/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1046548607/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (741732761/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (811323463/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (210563219/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt149.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt149.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt149.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt149.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-622606721/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2425949161/10000000000) := imul_px (-622606721/2500000000) (-2425949161/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (95007461/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (481644801/10000000000) := imul_nn (95007461/2500000000) (481644801/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-39732967/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (540981883/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (226582731/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4692909181/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp129 rp130 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt150.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt150.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt150.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt150.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-367702463/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1367578813/10000000000) := imul_px (-367702463/2500000000) (-1367578813/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-983013887/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-23401297/125000000) := imul_px (-983013887/5000000000) (-23401297/125000000) hp13 hs13 (by norm_num)
  have hS13 : (-934069761/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-82659693/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (829647961/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2820805421/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp131 rp132 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt151.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt151.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt151.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt151.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (408324201/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (919617347/10000000000) := imul_nn (408324201/5000000000) (919617347/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2158436367/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1039777467/5000000000) := imul_px (-2158436367/10000000000) (-1039777467/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-13143639/125000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (93020417/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-99828089/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (741250487/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt152.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt152.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt152.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt152.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2113182053/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1089776883/5000000000) := imul_nn (2113182053/10000000000) (1089776883/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-273492913/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-223899481/5000000000) := imul_px (-273492913/5000000000) (-223899481/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1061690933/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2272574183/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1046126271/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (11738061/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp135 rp136 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt153.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt153.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt153.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt153.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1625843267/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (429451623/2500000000) := imul_nn (1625843267/10000000000) (429451623/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1262895149/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (10897301/80000000) := imul_nn (1262895149/10000000000) (10897301/80000000) hp16 hs16 (by norm_num)
  have hS16 : (13437671/50000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (159615227/400000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (108384439/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (33112283/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp137 rp138 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (20061275385919395537/512000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (777429/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3081/2048) (11307/524288) (by norm_num) hx17
  have hc17r : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (219679683/2500000000) := cos_encl2 _ (3081/2048) (isub (224093579/5000000000) (219679683/2500000000) (imul_nn (663375791/10000000000) (663530099/10000000000) pt154.1 hd17.1 (by norm_num)) (imul_px (-215188633/10000000000) (215188633/10000000000) pt154.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992272057/10000000000) := sin_encl2 _ (3081/2048) (iadd (4980665867/5000000000) (9992272057/10000000000) (imul_nn (2493910421/2500000000) (9977962107/10000000000) pt154.2 hd17.1 (by norm_num)) (imul_px (-286199/200000000) (286199/200000000) pt154.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (219679683/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992272057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (9106083/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (18253053/1000000000) := imul_nn (9106083/1000000000) (18253053/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (2023902563/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2075629709/10000000000) := imul_nn (2023902563/10000000000) (2075629709/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (277859503/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (834582241/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2240671441/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3731243859/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp161 rp162 h1 h2
  have hx18r : (10232999912358303669/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2048840020585330981/51200000000000000) := imul_nn (10232999912358303669/256000000000000000) (2048840020585330981/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (595989/262144) (607467/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4701/2048) (5739/262144) (by norm_num) hx18
  have hc18r : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1292590669/2000000000) := cos_encl2 _ (4701/2048) (isub (-1698096273/2500000000) (-1292590669/2000000000) (imul_py (-828557931/1250000000) (-6626874989/10000000000) pt155.1 hd18.1 (by norm_num)) (imul_px (-40980411/2500000000) (40980411/2500000000) pt155.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238520889/312500000) := sin_encl2 _ (4701/2048) (iadd (7340646211/10000000000) (238520889/312500000) (imul_nn (7485760163/10000000000) (116993039/156250000) pt155.2 hd18.1 (by norm_num)) (imul_nx (-4534811/312500000) (4534811/312500000) pt155.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1292590669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (238520889/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-54676243/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-50862761/400000000) := imul_px (-54676243/400000000) (-50862761/400000000) hp18 hc18 (by norm_num)
  have hi18 : (1444252781/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (768002751/5000000000) := imul_nn (1444252781/10000000000) (768002751/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (282337791/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (145067109/500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1842462111/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5267249361/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp163 rp164 h1 h2
  have hx19r : (83395345206904428177/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5217913925956915309/128000000000000000) := imul_nn (83395345206904428177/2048000000000000000) (5217913925956915309/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (395977/131072) (401847/131072) hx19r (by norm_num)
  have hd19 := dtrig _ (6233/2048) (2935/131072) (by norm_num) hx19
  have hc19r : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927451081/10000000000) := cos_encl2 _ (6233/2048) (isub (-9973825173/10000000000) (-9927451081/10000000000) (imul_py (-9951885631/10000000000) (-9949390623/10000000000) pt158.1 hd19.1 (by norm_num)) (imul_px (-10969771/5000000000) (10969771/5000000000) pt158.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202627147/10000000000) := sin_encl2 _ (6233/2048) (iadd (756690827/10000000000) (1202627147/10000000000) (imul_nn (979536167/10000000000) (979781807/10000000000) pt158.2 hd19.1 (by norm_num)) (imul_nx (-11142267/500000000) (11142267/500000000) pt158.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9927451081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1202627147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1947840923/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-189469151/1000000000) := imul_px (-1947840923/10000000000) (-189469151/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (1444173/100000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (234867399/10000000000) := imul_nn (1444173/100000000) (234867399/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-16754749/312500000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (100665067/1000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1914670761/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (137552919/250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-448274127/10000000000) (119377587/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (2647911131/500000000) (38087651029/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-37008977537/10000000000) (-3599913869/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3875242739/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (20207459271/5000000000) := iadd (3875242739/2500000000) (20207459271/5000000000) (iadd (52509948493/10000000000) (4775878577/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7422877393/10000000000) (13936803271/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-245016137/1000000000) (-335067383/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (27439287/100000000) (4462480581/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-10210021059/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (13643035941/10000000000) := isub (-10210021059/10000000000) (13643035941/10000000000) (isub (-2873770239/5000000000) (16386964641/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (165785507/2000000000) (108424739/1250000000) hM hr19 (by norm_num)
  have u2 := imul_nn (79889281/400000000) (1625837459/5000000000) hT hi19 (by norm_num)
  have hY := iadd (70653989/250000000) (411907283/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26967324967/10000000000) (-26202806463/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-104589389/10000000000) (-7897821/1250000000) hM hi19 (by norm_num)
  have hYI := isub (-26904142399/10000000000) (-13049108537/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1919269418717/10000000000) (-76600092411/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (15126113891/10000000000) (4326477051/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (36283386189/1000000000) (93460787901/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (54611813/2500000000) (81291873/2000000000) hwi hi19 (by norm_num)
  have hZ := iadd (181526154571/5000000000) (374249610969/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3370915621/10000000000) (-716482989/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-11269345409/2500000000) (-13827973157/5000000000) hw hi19 (by norm_num)
  have hZI := isub (24285030693/10000000000) (527643121/125000000) g3 g4 (by norm_num)
  have hPR2 : (1503376923/1000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (1625731377/400000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (294560077/1000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (27280245079/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1503376923/1000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (294560077/1000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (71/128) (9/16) (14177/1024) (3276511/16777216) (1503376923/1000000000) (294560077/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_G4x_c38
end EM

#print axioms EM.RB2_G4x_c38.tile0
#print axioms EM.RB2_G4x_c38.tile1
#print axioms EM.RB2_G4x_c38.tile2
#print axioms EM.RB2_G4x_c38.tile3
#print axioms EM.RB2_G4x_c38.tile4
#print axioms EM.RB2_G4x_c38.tile5
