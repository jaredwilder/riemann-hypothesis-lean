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
namespace RB2_G4x_c40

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

theorem pt0 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4441785209/5000000000) ≤ Real.cos (5457/2048) ∧ Real.cos (5457/2048) ≤ (-8883570417/10000000000)) ∧ ((4591533147/10000000000) ≤ Real.sin (5457/2048) ∧ Real.sin (5457/2048) ≤ (1147883287/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4662307373/5000000000) ≤ Real.cos (757/2048) ∧ Real.cos (757/2048) ≤ (9324614747/10000000000)) ∧ ((1806347131/5000000000) ≤ Real.sin (757/2048) ∧ Real.sin (757/2048) ≤ (3612694263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4744131601/5000000000) ≤ Real.cos (1773/512) ∧ Real.cos (1773/512) ≤ (-9488263201/10000000000)) ∧ ((-1578991879/5000000000) ≤ Real.sin (1773/512) ∧ Real.sin (1773/512) ≤ (-3157983757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((95753677/100000000) ≤ Real.cos (12269/2048) ∧ Real.cos (12269/2048) ≤ (9575367701/10000000000)) ∧ ((-1441555879/5000000000) ≤ Real.sin (12269/2048) ∧ Real.sin (12269/2048) ≤ (-2883111757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1062896807/1250000000) ≤ Real.cos (7569/2048) ∧ Real.cos (7569/2048) ≤ (-1700634891/2000000000)) ∧ ((-210508049/400000000) ≤ Real.sin (7569/2048) ∧ Real.sin (7569/2048) ≤ (-657837653/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((288979033/500000000) ≤ Real.cos (10913/2048) ∧ Real.cos (10913/2048) ≤ (5779580661/10000000000)) ∧ ((-4080332321/5000000000) ≤ Real.sin (10913/2048) ∧ Real.sin (10913/2048) ≤ (-8160664641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8745216737/10000000000) ≤ Real.cos (1037/2048) ∧ Real.cos (1037/2048) ≤ (4372608369/5000000000)) ∧ ((4849864349/10000000000) ≤ Real.sin (1037/2048) ∧ Real.sin (1037/2048) ≤ (96997287/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9942367717/10000000000) ≤ Real.cos (3107/1024) ∧ Real.cos (3107/1024) ≤ (-2485591929/2500000000)) ∧ ((536032691/5000000000) ≤ Real.sin (3107/1024) ∧ Real.sin (3107/1024) ≤ (1072065383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1346625681/2500000000) ≤ Real.cos (4243/1024) ∧ Real.cos (4243/1024) ≤ (-5386502723/10000000000)) ∧ ((-52658091/62500000) ≤ Real.sin (4243/1024) ∧ Real.sin (4243/1024) ≤ (-8425294559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9878964139/10000000000) ≤ Real.cos (12549/2048) ∧ Real.cos (12549/2048) ≤ (493948207/500000000)) ∧ ((-1551150393/10000000000) ≤ Real.sin (12549/2048) ∧ Real.sin (12549/2048) ≤ (-193893799/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7389688033/10000000000) ≤ Real.cos (757/1024) ∧ Real.cos (757/1024) ≤ (3694844017/5000000000)) ∧ ((3368698219/5000000000) ≤ Real.sin (757/1024) ∧ Real.sin (757/1024) ≤ (6737396439/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-87934037/10000000000) ≤ Real.cos (3235/2048) ∧ Real.cos (3235/2048) ≤ (-21983509/2500000000)) ∧ ((2499903343/2500000000) ≤ Real.sin (3235/2048) ∧ Real.sin (3235/2048) ≤ (9999613373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((4806944557/5000000000) ≤ Real.cos (12297/2048) ∧ Real.cos (12297/2048) ≤ (1922777823/2000000000)) ∧ ((-550386631/2000000000) ≤ Real.sin (12297/2048) ∧ Real.sin (12297/2048) ≤ (-1375966577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-2845899591/10000000000) ≤ Real.cos (119/64) ∧ Real.cos (119/64) ≤ (-284589959/1000000000)) ∧ ((958649339/1000000000) ≤ Real.sin (119/64) ∧ Real.sin (119/64) ≤ (9586493391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-2104977533/2500000000) ≤ Real.cos (7601/2048) ∧ Real.cos (7601/2048) ≤ (-8419910131/10000000000)) ∧ ((-5394915513/10000000000) ≤ Real.sin (7601/2048) ∧ Real.sin (7601/2048) ≤ (-674364439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((5914257779/10000000000) ≤ Real.cos (10947/2048) ∧ Real.cos (10947/2048) ≤ (295712889/500000000)) ∧ ((-8063594417/10000000000) ≤ Real.sin (10947/2048) ∧ Real.sin (10947/2048) ≤ (-503974651/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((4329309273/5000000000) ≤ Real.cos (1073/2048) ∧ Real.cos (1073/2048) ≤ (8658618547/10000000000)) ∧ ((1250707921/2500000000) ≤ Real.sin (1073/2048) ∧ Real.sin (1073/2048) ≤ (1000566337/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-2714572361/10000000000) ≤ Real.cos (945/512) ∧ Real.cos (945/512) ≤ (-67864309/250000000)) ∧ ((9624505021/10000000000) ≤ Real.sin (945/512) ∧ Real.sin (945/512) ≤ (4812252511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-4980273501/5000000000) ≤ Real.cos (1563/512) ∧ Real.cos (1563/512) ≤ (-9960547001/10000000000)) ∧ ((887413903/10000000000) ≤ Real.sin (1563/512) ∧ Real.sin (1563/512) ≤ (55463369/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-522092929/1000000000) ≤ Real.cos (4263/1024) ∧ Real.cos (4263/1024) ≤ (-5220929289/10000000000)) ∧ ((-1066110757/1250000000) ≤ Real.sin (4263/1024) ∧ Real.sin (4263/1024) ≤ (-1705777211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((920947793/2000000000) ≤ Real.cos (10631/2048) ∧ Real.cos (10631/2048) ≤ (2302369483/5000000000)) ∧ ((-1775346491/2000000000) ≤ Real.sin (10631/2048) ∧ Real.sin (10631/2048) ≤ (-4438366227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((9908695283/10000000000) ≤ Real.cos (12591/2048) ∧ Real.cos (12591/2048) ≤ (2477173821/2500000000)) ∧ ((-337060619/2500000000) ≤ Real.sin (12591/2048) ∧ Real.sin (12591/2048) ≤ (-53929699/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((7246610659/10000000000) ≤ Real.cos (1557/2048) ∧ Real.cos (1557/2048) ≤ (362330533/500000000)) ∧ ((861381829/1250000000) ≤ Real.sin (1557/2048) ∧ Real.sin (1557/2048) ≤ (6891054633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-15136633/500000000) ≤ Real.cos (3279/2048) ∧ Real.cos (3279/2048) ≤ (-302732659/10000000000)) ∧ ((2498854149/2500000000) ≤ Real.sin (3279/2048) ∧ Real.sin (3279/2048) ≤ (9995416597/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-4403061557/5000000000) ≤ Real.cos (5423/2048) ∧ Real.cos (5423/2048) ≤ (-8806123113/10000000000)) ∧ ((1184593699/2500000000) ≤ Real.sin (5423/2048) ∧ Real.sin (5423/2048) ≤ (4738374797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((9398406403/10000000000) ≤ Real.cos (357/1024) ∧ Real.cos (357/1024) ≤ (2349601601/2500000000)) ∧ ((3416131887/10000000000) ≤ Real.sin (357/1024) ∧ Real.sin (357/1024) ≤ (213508243/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-9561097607/10000000000) ≤ Real.cos (7043/2048) ∧ Real.cos (7043/2048) ≤ (-4780548803/5000000000)) ∧ ((-1465043733/5000000000) ≤ Real.sin (7043/2048) ∧ Real.sin (7043/2048) ≤ (-586017493/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((9494496941/10000000000) ≤ Real.cos (6107/1024) ∧ Real.cos (6107/1024) ≤ (4747248471/5000000000)) ∧ ((-1569596113/5000000000) ≤ Real.sin (6107/1024) ∧ Real.sin (6107/1024) ≤ (-125567689/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-8663455501/10000000000) ≤ Real.cos (7505/2048) ∧ Real.cos (7505/2048) ≤ (-17326911/20000000)) ∧ ((-4994450801/10000000000) ≤ Real.sin (7505/2048) ∧ Real.sin (7505/2048) ≤ (-12486127/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-1094600467/5000000000) ≤ Real.cos (3669/2048) ∧ Real.cos (3669/2048) ≤ (-2189200933/10000000000)) ∧ ((4878713951/5000000000) ≤ Real.sin (3669/2048) ∧ Real.sin (3669/2048) ≤ (9757427903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-2853707153/5000000000) ≤ Real.cos (8407/2048) ∧ Real.cos (8407/2048) ≤ (-1141482861/2000000000)) ∧ ((-8211298433/10000000000) ≤ Real.sin (8407/2048) ∧ Real.sin (8407/2048) ≤ (-64150769/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((1533201717/2000000000) ≤ Real.cos (357/512) ∧ Real.cos (357/512) ≤ (3833004293/5000000000)) ∧ ((6421239161/10000000000) ≤ Real.sin (357/512) ∧ Real.sin (357/512) ≤ (3210619581/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((-9838979993/10000000000) ≤ Real.cos (3401/1024) ∧ Real.cos (3401/1024) ≤ (-1229872499/1250000000)) ∧ ((-1787308791/10000000000) ≤ Real.sin (3401/1024) ∧ Real.sin (3401/1024) ≤ (-178730879/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-8845151493/10000000000) ≤ Real.cos (85/32) ∧ Real.cos (85/32) ≤ (-2211287873/2500000000)) ∧ ((4665114691/10000000000) ≤ Real.sin (85/32) ∧ Real.sin (85/32) ≤ (1166278673/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((9362884239/10000000000) ≤ Real.cos (735/2048) ∧ Real.cos (735/2048) ≤ (117036053/125000000)) ∧ ((878080247/2500000000) ≤ Real.sin (735/2048) ∧ Real.sin (735/2048) ≤ (3512320989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-4762309239/5000000000) ≤ Real.cos (1767/512) ∧ Real.cos (1767/512) ≤ (-9524618477/10000000000)) ∧ ((-3046578879/10000000000) ≤ Real.sin (1767/512) ∧ Real.sin (1767/512) ≤ (-1523289439/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((9535056483/10000000000) ≤ Real.cos (12241/2048) ∧ Real.cos (12241/2048) ≤ (2383764121/2500000000)) ∧ ((-3013751459/10000000000) ≤ Real.sin (12241/2048) ∧ Real.sin (12241/2048) ≤ (-1506875729/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((-2563864227/10000000000) ≤ Real.cos (937/512) ∧ Real.cos (937/512) ≤ (-1281932113/5000000000)) ∧ ((1933148729/2000000000) ≤ Real.sin (937/512) ∧ Real.sin (937/512) ≤ (4832871823/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((-8584362853/10000000000) ≤ Real.cos (7537/2048) ∧ Real.cos (7537/2048) ≤ (-2146090713/2500000000)) ∧ ((-5129202123/10000000000) ≤ Real.sin (7537/2048) ∧ Real.sin (7537/2048) ≤ (-2564601061/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((5643310657/10000000000) ≤ Real.cos (10879/2048) ∧ Real.cos (10879/2048) ≤ (2821655329/5000000000)) ∧ ((-4127742871/5000000000) ≤ Real.sin (10879/2048) ∧ Real.sin (10879/2048) ≤ (-8255485741/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((8829112809/10000000000) ≤ Real.cos (1001/2048) ∧ Real.cos (1001/2048) ≤ (882911281/1000000000)) ∧ ((4695398491/10000000000) ≤ Real.sin (1001/2048) ∧ Real.sin (1001/2048) ≤ (1173849623/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-2365115739/10000000000) ≤ Real.cos (1853/1024) ∧ Real.cos (1853/1024) ≤ (-1182557869/5000000000)) ∧ ((1943257343/2000000000) ≤ Real.sin (1853/1024) ∧ Real.sin (1853/1024) ≤ (2429071679/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((-396806039/400000000) ≤ Real.cos (6175/2048) ∧ Real.cos (6175/2048) ≤ (-4960075487/5000000000)) ∧ ((630595879/5000000000) ≤ Real.sin (6175/2048) ∧ Real.sin (6175/2048) ≤ (1261191759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1110004287/2000000000) ≤ Real.cos (4223/1024) ∧ Real.cos (4223/1024) ≤ (-2775010717/5000000000)) ∧ ((-8318489171/10000000000) ≤ Real.sin (4223/1024) ∧ Real.sin (4223/1024) ≤ (-831848917/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((2122863689/5000000000) ≤ Real.cos (10549/2048) ∧ Real.cos (10549/2048) ≤ (4245727379/10000000000)) ∧ ((-2263484579/2500000000) ≤ Real.sin (10549/2048) ∧ Real.sin (10549/2048) ≤ (-1810787663/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((492253917/500000000) ≤ Real.cos (12507/2048) ∧ Real.cos (12507/2048) ≤ (9845078341/10000000000)) ∧ ((-438351491/2500000000) ≤ Real.sin (12507/2048) ∧ Real.sin (12507/2048) ≤ (-1753405963/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((7529507887/10000000000) ≤ Real.cos (1471/2048) ∧ Real.cos (1471/2048) ≤ (470594243/625000000)) ∧ ((3290384133/5000000000) ≤ Real.sin (1471/2048) ∧ Real.sin (1471/2048) ≤ (6580768267/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((126905173/10000000000) ≤ Real.cos (3191/2048) ∧ Real.cos (3191/2048) ≤ (63452587/5000000000)) ∧ ((9999194721/10000000000) ≤ Real.sin (3191/2048) ∧ Real.sin (3191/2048) ≤ (4999597361/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6768834603/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3362586777/5000000000) := imul_px (-6768834603/10000000000) (-3362586777/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-641079587/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-618665151/5000000000) := imul_px (-641079587/5000000000) (-618665151/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3231165397/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1637413223/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-641079587/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-618665151/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4924420507/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-194424011/400000000) := imul_px (-4924420507/10000000000) (-194424011/400000000) hp3 hc3 (by norm_num)
  have hi3 : (249685821/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (320091021/1250000000) := imul_nn (249685821/1000000000) (320091021/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-169325511/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1585773829/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (303674759/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (661698933/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4359875487/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4425681009/10000000000) := imul_nn (4359875487/10000000000) (4425681009/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (834678899/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (216837691/1250000000) := imul_nn (834678899/5000000000) (216837691/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2666620377/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (141995359/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1442028417/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1529049697/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-39931171/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-196328353/500000000) := imul_px (-39931171/100000000) (-196328353/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-675726043/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-321185207/2500000000) := imul_px (-675726043/5000000000) (-321185207/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1326496723/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-27166497/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (383151187/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (886679283/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1793370309/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3652374587/10000000000) := imul_nn (1793370309/5000000000) (3652374587/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-280586711/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-528820767/5000000000) := imul_px (-280586711/2500000000) (-528820767/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (452048779/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2565714707/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (25641119/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (89464629/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-194530349/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-908643127/10000000000) := imul_px (-194530349/2000000000) (-908643127/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3314483891/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1689709881/5000000000) := imul_nn (3314483891/10000000000) (1689709881/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (25751843/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (82853579/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (744948359/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2047568397/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2785469041/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542712791/2000000000) := imul_px (-2785469041/10000000000) (-542712791/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1737597063/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-833015139/5000000000) := imul_px (-1737597063/10000000000) (-833015139/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1497876891/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-8451939/80000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (496786183/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (607276629/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1717027289/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1789324497/10000000000) := imul_nn (1717027289/10000000000) (1789324497/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2511538423/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-487822621/2000000000) := imul_px (-2511538423/10000000000) (-487822621/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (109575199/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (366416061/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-524393691/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-10006589/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2470374553/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (126994189/500000000) := imul_nn (2470374553/10000000000) (126994189/500000000) hp10 hc10 (by norm_num)
  have hi10 : (169367447/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (177986219/1250000000) := imul_nn (169367447/1250000000) (177986219/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2689524951/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1636357951/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (166109177/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1413883163/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-721577211/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-660763817/10000000000) := imul_px (-721577211/10000000000) (-660763817/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2599841609/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (106472019/400000000) := imul_nn (2599841609/10000000000) (106472019/400000000) hp11 hs11 (by norm_num)
  have hS11 : (98397387/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (522390417/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1715193747/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2037841819/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1303662857/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-510352481/2000000000) := imul_px (-1303662857/5000000000) (-510352481/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (250802977/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (152984191/5000000000) := imul_nn (250802977/10000000000) (152984191/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-319688987/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (752371/125000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3681190471/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (219082601/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-171525661/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-652182173/5000000000) := imul_px (-171525661/1250000000) (-652182173/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2127202457/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1029486267/5000000000) := imul_px (-2127202457/10000000000) (-1029486267/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1005791631/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-622087333/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (776994007/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1161339743/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1023779761/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (544478529/5000000000) := imul_nn (1023779761/10000000000) (544478529/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2172626793/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-105350197/500000000) := imul_px (-2172626793/10000000000) (-105350197/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-987803501/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-19402201/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-618638779/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (107837773/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (17522553/78125000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (459684161/2000000000) := imul_nn (17522553/78125000) (459684161/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-24001829/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-41188857/1250000000) := imul_px (-24001829/625000000) (-41188857/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1255083283/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2143203197/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1002668043/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-11383531/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39371453002998159369/1024000000000000000) := imul_nn (7869993088074953017/204800000000000000) (39371453002998159369/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (95497/131072) (98295/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (757/1024) (1399/131072) (by norm_num) hx16
  have hc16r : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (746159979/1000000000) := cos_encl2 _ (757/1024) (isub (1463471069/2000000000) (746159979/1000000000) (imul_nn (7389267101/10000000000) (3694844017/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-17977939/2500000000) (17977939/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1704067611/2500000000) := sin_encl2 _ (757/1024) (iadd (6658138657/10000000000) (1704067611/2500000000) (imul_nn (3368506331/5000000000) (6737396439/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-15774801/2000000000) (15774801/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (746159979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1704067611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (32127779/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1673926119/10000000000) := imul_nn (32127779/200000000) (1673926119/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (182708777/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1529153727/10000000000) := imul_nn (182708777/1250000000) (1529153727/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2861472233/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (954282329/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (459002173/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1415318417/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160929351155787961911/4096000000000000000) := imul_nn (4021038038550450463/102400000000000000) (160929351155787961911/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1667599/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3235/2048) (11279/1048576) (by norm_num) hx17
  have hc17r : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (981591/500000000) := cos_encl2 _ (3235/2048) (isub (-39098961/2000000000) (981591/500000000) (imul_py (-87934037/10000000000) (-21982237/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-1680637/156250000) (1680637/156250000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000111847/2000000000) := sin_encl2 _ (3235/2048) (iadd (9998089021/10000000000) (2000111847/2000000000) (imul_nn (9999034883/10000000000) (9999613373/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-472931/5000000000) (472931/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (981591/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2000111847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-42446961/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (170503/400000000) := imul_px (-42446961/10000000000) (170503/400000000) hp17 hc17 (by norm_num)
  have hi17 : (2123317787/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2171379159/10000000000) := imul_nn (2123317787/10000000000) (2171379159/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (352378159/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3821391891/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (64557999/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (448337197/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-70456913/400000000) (-638685413/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (17895300797/5000000000) (49738283451/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-721598337/10000000000) (2898551/400000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (2081723777/625000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (121333441/25000000) := iadd (2081723777/625000000) (121333441/25000000) (iadd (34029178769/10000000000) (387687301/80000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4883913107/1250000000) (52992890821/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-826621707/5000000000) (-1170113731/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (36096402379/10000000000) (36913445703/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (831993221/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1159358241/625000000) := isub (831993221/2500000000) (1159358241/625000000) (isub (40241418587/10000000000) (10929226847/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1964781/10000000000) (19565397/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (2942889423/1000000000) (15055726027/5000000000) hT hi17 (by norm_num)
  have hY := iadd (29426929449/10000000000) (30131017451/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-588630331/10000000000) (7388871/1250000000) hT hr17 (by norm_num)
  have v2 := imul_py (-500435041/5000000000) (-240532093/2500000000) hM hi17 (by norm_num)
  have hYI := isub (373498041/10000000000) (21199621/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925577355029/10000000000) (-961700364351/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2707004547/2500000000) (3250179291/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-82079179/1000000000) (817349069/1000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2299132361/10000000000) (2822948631/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (1478340571/10000000000) (10996439321/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-27592047/5000000000) (2770827/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-26132240861/625000000) (-204199548939/5000000000) hw hi17 (by norm_num)
  have hZI := isub (51042989223/1250000000) (41812139543/1000000000) g3 g4 (by norm_num)
  have hPR2 : (18249318473/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (33873815791/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (479966821/1000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (255157469/125000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18249318473/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (479966821/1000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (69/128) (35/64) (56801/4096) (1821383/8388608) (18249318473/10000000000) (479966821/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6761891489/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-671839223/1000000000) := imul_px (-6761891489/10000000000) (-671839223/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1317607559/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1274318457/10000000000) := imul_px (-1317607559/10000000000) (-1274318457/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3238108511/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (328160777/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1317607559/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1274318457/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-989024397/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4881540119/10000000000) := imul_px (-989024397/2000000000) (-4881540119/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (245631131/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1259939787/5000000000) := imul_nn (245631131/1000000000) (1259939787/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-853506737/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1599932349/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1138703751/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1245561117/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (868388033/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2204127551/5000000000) := imul_nn (868388033/2000000000) (2204127551/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1713885789/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (890039827/5000000000) := imul_nn (1713885789/10000000000) (890039827/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2634926691/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2808322753/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (142629477/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3025640771/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3976902943/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1955009879/5000000000) := imul_px (-3976902943/10000000000) (-1955009879/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-279957447/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-333219771/2500000000) := imul_px (-279957447/2000000000) (-333219771/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-335494063/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-220339401/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (290560461/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1692761687/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (450188831/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1833360949/5000000000) := imul_nn (450188831/1250000000) (1833360949/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-536300411/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-201643703/2000000000) := imul_px (-536300411/5000000000) (-201643703/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (564883599/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2565024893/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (380201483/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (171135793/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-63858969/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-957396861/10000000000) := imul_px (-63858969/625000000) (-957396861/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (825031517/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3365513719/10000000000) := imul_nn (825031517/2500000000) (3365513719/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (309447723/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (6279797/39062500) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3680327551/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4050056891/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2758869043/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-671581267/2500000000) := imul_px (-2758869043/10000000000) (-671581267/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-890393679/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-68333597/400000000) := imul_px (-890393679/5000000000) (-68333597/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-1521078151/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-269674259/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1899540193/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1170858483/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1757703301/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (915171169/5000000000) := imul_nn (1757703301/10000000000) (915171169/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2482245451/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1204763959/5000000000) := imul_px (-2482245451/10000000000) (-1204763959/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (4732503/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (375822651/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-291352629/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-8476369/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2445193397/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2515461299/10000000000) := imul_nn (2445193397/10000000000) (2515461299/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1398202087/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1468261511/10000000000) := imul_nn (1398202087/10000000000) (1468261511/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2681818547/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3267106601/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (815496829/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1400450559/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-769533613/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-353817421/5000000000) := imul_px (-769533613/10000000000) (-353817421/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1293281129/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (264926397/1000000000) := imul_nn (1293281129/5000000000) (264926397/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (956142467/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2559471759/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3402059087/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4049714529/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-326446391/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2556945479/10000000000) := imul_px (-326446391/1250000000) (-2556945479/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (203873741/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (257073501/10000000000) := imul_nn (203873741/10000000000) (257073501/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-349643097/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (63157/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (901483207/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (430678803/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-133085261/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-631729929/5000000000) := imul_px (-133085261/1000000000) (-631729929/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-215274917/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2084884629/10000000000) := imul_px (-215274917/1000000000) (-2084884629/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-507534701/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-630466789/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (726591829/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2221903401/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1066273383/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (282925057/2500000000) := imul_nn (1066273383/10000000000) (282925057/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2151218339/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-130329967/625000000) := imul_px (-2151218339/10000000000) (-130329967/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-963865421/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2584667/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-698034681/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (136623929/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (562532259/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2304835573/10000000000) := imul_nn (562532259/2500000000) (2304835573/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-42117561/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-11333059/400000000) := imul_px (-42117561/1250000000) (-11333059/400000000) hp15 hs15 (by norm_num)
  have hS15 : (257252723/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2175602223/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1034975169/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-73351273/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78742906005944232221/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (78742906005944232221/2048000000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (785979/1048576) (808389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1557/2048) (11205/1048576) (by norm_num) hx16
  have hc16r : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1830061981/2500000000) := cos_encl2 _ (1557/2048) (isub (7172559653/10000000000) (1830061981/2500000000) (imul_nn (7246196917/10000000000) (362330533/500000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-4602329/625000000) (4602329/625000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (348424567/500000000) := sin_encl2 _ (1557/2048) (iadd (1703306121/2500000000) (348424567/500000000) (imul_nn (6890661191/10000000000) (6891054633/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-77436707/10000000000) (77436707/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1830061981/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (348424567/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (314920351/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (328443083/2000000000) := imul_nn (314920351/2000000000) (328443083/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (747858209/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (195412847/1250000000) := imul_nn (747858209/5000000000) (195412847/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (286086537/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1908908819/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (460741249/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (141660023/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40232337788920933019/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (40232337788920933019/1024000000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1667525/1048576) (1690171/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3279/2048) (11323/1048576) (by norm_num) hx17
  have hc17r : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-97389979/5000000000) := cos_encl2 _ (3279/2048) (isub (-41066771/1000000000) (-97389979/5000000000) (imul_py (-15136633/500000000) (-2364961/78125000) pt63.1 hd17.1 (by norm_num)) (imul_px (-2158701/200000000) (2158701/200000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999342821/5000000000) := sin_encl2 _ (3279/2048) (iadd (1998312957/2000000000) (4999342821/5000000000) (imul_nn (999483383/1000000000) (9995416597/10000000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-653809/2000000000) (653809/2000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-97389979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4999342821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-17833309/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-41365879/10000000000) := imul_px (-17833309/2000000000) (-41365879/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2121932219/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1085486177/5000000000) := imul_nn (2121932219/10000000000) (1085486177/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (110867953/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3776451759/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (645668367/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (448446573/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp65 rp66 h1 h2
  have hx18r : (20522000777525827303/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (16041563256328683/400000000000000) := imul_nn (20522000777525827303/512000000000000000) (16041563256328683/400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2498669/1048576) (2522003/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4903/2048) (11667/1048576) (by norm_num) hx18
  have hc18r : (-1481842391/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1814368027/2500000000) := cos_encl2 _ (4903/2048) (isub (-1481842391/2000000000) (-1814368027/2500000000) (imul_py (-1466713801/2000000000) (-3666557529/5000000000) pt64.1 hd18.1 (by norm_num)) (imul_px (-1512859/200000000) (1512859/200000000) pt64.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6716420559/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3440017781/5000000000) := sin_encl2 _ (4903/2048) (iadd (6716420559/10000000000) (3440017781/5000000000) (imul_nn (6798017649/10000000000) (849804809/1250000000) pt64.2 hd18.1 (by norm_num)) (imul_nx (-8159709/1000000000) (8159709/1000000000) pt64.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1481842391/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1814368027/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6716420559/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3440017781/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1559918679/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-74692667/500000000) := imul_px (-1559918679/10000000000) (-74692667/500000000) hp18 hc18 (by norm_num)
  have hi18 : (345621283/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1448507081/10000000000) := imul_nn (345621283/2500000000) (1448507081/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (605890073/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2282598419/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (19825793/50000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1007215933/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1052135209/10000000000) (-274543939/5000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (54986565829/10000000000) (8734450669/1250000000) hT hI18 (by norm_num)
  have e3 := icmul (-14039268111/5000000000) (-672234003/250000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (12927947199/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (21218578677/5000000000) := iadd (12927947199/5000000000) (21218578677/5000000000) (iadd (2696721531/500000000) (34663258737/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8402139169/5000000000) (3958881633/1250000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2321317971/10000000000) (-179671249/1000000000) hM hI18 (by norm_num)
  have f3 := icmul (3110591547/1250000000) (13036563729/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-747213663/1000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (9107638659/10000000000) := isub (-747213663/1000000000) (9107638659/10000000000) (isub (4650247707/2500000000) (6798474207/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (338451147/5000000000) (719025017/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (9585759031/5000000000) (20098035749/10000000000) hT hi18 (by norm_num)
  have hY := iadd (4962105089/2500000000) (10408530383/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2705483959/1250000000) (-20715909073/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-667671233/10000000000) (-25057543/400000000) hM hi18 (by norm_num)
  have hYI := isub (-21017433097/10000000000) (-250602973/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963838500977/5000000000) (-1925499230027/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10833930969/10000000000) (333/256) hT h2s (by norm_num)
  have g1 := imul_nx (143820672797/5000000000) (300701936243/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (5850683/39062500) (471047713/2500000000) hwi hi18 (by norm_num)
  have hZ := iadd (144569560221/5000000000) (60517225419/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-202911297/1000000000) (-404607599/2500000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-139612689361/5000000000) (-133098702859/5000000000) hw hi18 (by norm_num)
  have hZI := isub (66042073187/2500000000) (138803474163/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8392985527/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (8478452219/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (754996729/2000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (10450786281/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8392985527/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (754996729/2000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (69/128) (35/64) (111/8) (3532237/16777216) (8392985527/5000000000) (754996729/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3372220177/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6701681371/10000000000) := imul_px (-3372220177/5000000000) (-6701681371/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1205232151/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1162897899/10000000000) := imul_px (-1205232151/10000000000) (-1162897899/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1627779823/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3298318629/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1205232151/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1162897899/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-242014361/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4776536091/10000000000) := imul_px (-242014361/500000000) (-4776536091/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1277699199/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (654830721/2500000000) := imul_nn (1277699199/5000000000) (654830721/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-792363787/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-739108731/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1350166247/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (291284997/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4347617509/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (882414443/2000000000) := imul_nn (4347617509/10000000000) (882414443/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (390034689/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (101503231/625000000) := imul_nn (390034689/2500000000) (101503231/625000000) hp4 hs4 (by norm_num)
  have hS4 : (552577987/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2933854753/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2910305003/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3080476681/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-248299437/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1953981343/5000000000) := imul_px (-248299437/625000000) (-1953981343/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1240115893/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-117529713/1000000000) := imul_px (-1240115893/10000000000) (-117529713/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1209901057/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-974107933/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (167018911/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1905179551/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3506091089/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3572115157/10000000000) := imul_nn (3506091089/10000000000) (3572115157/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-150412051/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1137299967/10000000000) := imul_px (-150412051/1250000000) (-1137299967/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (143511877/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (324750903/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (233446351/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (23996237/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-43049989/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-798005181/10000000000) := imul_px (-43049989/500000000) (-798005181/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1645289999/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1676876947/5000000000) := imul_nn (1645289999/5000000000) (1676876947/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (358797563/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1800002043/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (37574727/100000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2060816739/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2791330369/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2721057989/10000000000) := imul_px (-2791330369/10000000000) (-2721057989/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-406006103/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-777043297/5000000000) := imul_px (-406006103/2500000000) (-777043297/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1356140117/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-460527973/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (66670259/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (641886721/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (803226411/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (419197163/2500000000) := imul_nn (803226411/5000000000) (419197163/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2524343599/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-613441029/2500000000) := imul_px (-2524343599/10000000000) (-613441029/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (50062541/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (377866353/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-390895311/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (7111423/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt91.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (77257579/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (317538581/1250000000) := imul_nn (77257579/312500000) (317538581/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (622299707/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1312505203/10000000000) := imul_nn (622299707/5000000000) (1312505203/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2722555233/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1648020677/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (853704103/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1426287971/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp95 rp96 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-38385059/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-138776199/2500000000) := imul_px (-38385059/625000000) (-138776199/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2574949741/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2634646371/10000000000) := imul_nn (2574949741/10000000000) (2634646371/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2108394289/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1370468279/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (857163461/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2030467171/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt97.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt97.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt97.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt97.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-127289659/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-99587191/400000000) := imul_px (-127289659/500000000) (-99587191/400000000) hp12 hc12 (by norm_num)
  have hi12 : (34128859/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (397042841/10000000000) := imul_nn (34128859/1000000000) (397042841/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-437398891/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (251256783/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1884971217/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4457977183/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt100.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-711798391/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1356138753/10000000000) := imul_px (-711798391/5000000000) (-1356138753/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2033289141/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-245705243/1250000000) := imul_px (-2033289141/10000000000) (-245705243/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1860995673/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-110488197/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1736653293/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2492335239/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt103.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt103.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt103.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt103.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (459219393/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (981735289/10000000000) := imul_nn (459219393/5000000000) (981735289/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-433531207/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-131505667/625000000) := imul_px (-433531207/2000000000) (-131505667/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-942556887/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-123146681/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-215501371/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (388244567/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp107 rp108 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt106.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2178981483/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2234911081/10000000000) := imul_nn (2178981483/10000000000) (2234911081/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-467701579/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-51577793/1250000000) := imul_px (-467701579/10000000000) (-51577793/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (309106149/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (5279411/25000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-898704321/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-24377777/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp110 rp111 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39328477877803428891/1024000000000000000) := imul_nn (19653495157590031517/512000000000000000) (39328477877803428891/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719969/1048576) (742303/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (357/512) (11167/1048576) (by norm_num) hx16
  have hc16r : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (241699773/312500000) := cos_encl2 _ (357/512) (isub (474824357/625000000) (241699773/312500000) (imul_nn (3832786931/5000000000) (3833004293/5000000000) pt109.1 hd16.1 (by norm_num)) (imul_px (-1367683/200000000) (1367683/200000000) pt109.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6502879709/10000000000) := sin_encl2 _ (357/512) (iadd (6339234479/10000000000) (6502879709/10000000000) (imul_nn (3210437513/5000000000) (3210619581/5000000000) pt109.2 hd16.1 (by norm_num)) (imul_px (-81640547/10000000000) (81640547/10000000000) pt109.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (474824357/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (241699773/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6339234479/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6502879709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1632083293/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1697944041/10000000000) := imul_nn (1632083293/10000000000) (1697944041/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1361840243/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1427587947/10000000000) := imul_nn (1361840243/10000000000) (1427587947/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2868507889/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3809708441/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (231567961/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (140321017/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-863137069/5000000000) (-1277382419/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (6411990201/10000000000) (19437681113/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (1632083293/625000000) (1697944041/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (30799048751/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (906548067/200000000) := iadd (30799048751/10000000000) (906548067/200000000) (iadd (4685716063/10000000000) (9080149347/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7942741473/2000000000) (13193301223/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-635829609/10000000000) (-41248043/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (1361840243/625000000) (1427587947/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4269635107/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (31619590613/10000000000) := isub (4269635107/2500000000) (31619590613/10000000000) (isub (1995997379/500000000) (53409034501/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-384690447/5000000000) (-726787091/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (9427152893/5000000000) (19775369269/10000000000) hT hi16 (by norm_num)
  have hY := iadd (4521231223/2500000000) (9524291089/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11297873459/5000000000) (23520421617/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-646875789/10000000000) (-606444483/10000000000) hM hi16 (by norm_num)
  have hYI := isub (23202191401/10000000000) (12083648703/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-960687086881/5000000000) (-1919199838637/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (811214447/625000000) (15150947571/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-40779822861/1250000000) (-39153674907/1250000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1767591167/10000000000) (1081465507/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-324470991721/10000000000) (-155533234121/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2118351273/10000000000) (514509223/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-137146530607/5000000000) (-261364357461/10000000000) hw hi16 (by norm_num)
  have hZI := isub (131741354367/5000000000) (276865607329/10000000000) g3 g4 (by norm_num)
  have hPR2 : (979240229/500000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (34664803049/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6367197499/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (4292100657/2000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (979240229/500000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6367197499/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (35/64) (71/128) (56739/4096) (1841565/8388608) (979240229/500000000) (6367197499/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56739/4096) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56739/4096) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp68 rp69 h1 h2
  have hx2r : (19664238938868947673/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (19664238938868947673/2048000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (869923/262144) (871389/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3401/1024) (733/262144) (by norm_num) hx2
  have hc2r : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833943903/10000000000) := cos_encl2 _ (3401/1024) (isub (-4921988809/5000000000) (-9833943903/10000000000) (imul_py (-9838979993/10000000000) (-1229867691/1250000000) pt112.1 hd2.1 (by norm_num)) (imul_nx (-39981/80000000) (39981/80000000) pt112.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175979031/1000000000) := sin_encl2 _ (3401/1024) (iadd (-1814820283/10000000000) (-175979031/1000000000) (imul_py (-1787308791/10000000000) (-893650901/5000000000) pt112.2 hd2.1 (by norm_num)) (imul_nx (-6877873/2500000000) (6877873/2500000000) pt112.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9833943903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-175979031/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6738215969/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6694992001/10000000000) := imul_px (-6738215969/10000000000) (-6694992001/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-621123467/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-149759117/1250000000) := imul_px (-621123467/5000000000) (-149759117/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3261784031/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3305007999/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-621123467/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-149759117/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp71 rp72 h1 h2
  have hx3r : (31167081323343506271/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (31167081323343506271/2048000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2780749/1048576) (2789811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (85/32) (4531/1048576) (by norm_num) hx3
  have hc3r : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412455247/5000000000) := cos_encl2 _ (85/32) (isub (-8865309913/10000000000) (-4412455247/5000000000) (imul_py (-8845151493/10000000000) (-4422534457/5000000000) pt113.1 hd3.1 (by norm_num)) (imul_px (-1007921/500000000) (1007921/500000000) pt113.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351667731/5000000000) := sin_encl2 _ (85/32) (iadd (4626850367/10000000000) (2351667731/5000000000) (imul_nn (4665071137/10000000000) (1166278673/2500000000) pt113.2 hd3.1 (by norm_num)) (imul_nx (-3822077/1000000000) (3822077/1000000000) pt113.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4412455247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2351667731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-972295697/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-959592853/2000000000) := imul_px (-972295697/2000000000) (-959592853/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (314443171/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2579172571/10000000000) := imul_nn (314443171/1250000000) (2579172571/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-799847227/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-746478133/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (636649217/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (276219927/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp74 rp75 h1 h2
  have hx4r : (39328477877764278981/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (39328477877764278981/2048000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (370645/1048576) (381995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (735/2048) (5675/1048576) (by norm_num) hx4
  have hc4r : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381893279/10000000000) := cos_encl2 _ (735/2048) (isub (2335934519/2500000000) (9381893279/10000000000) (imul_nn (1872549423/2000000000) (117036053/125000000) pt114.1 hd4.1 (by norm_num)) (imul_px (-19009039/10000000000) (19009039/10000000000) pt114.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (222687117/625000000) := sin_encl2 _ (735/2048) (iadd (692319333/2000000000) (222687117/625000000) (imul_nn (878067387/2500000000) (3512320989/10000000000) pt114.2 hd4.1 (by norm_num)) (imul_px (-50672883/10000000000) (50672883/10000000000) pt114.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9381893279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (222687117/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (270673293/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4395811411/10000000000) := imul_nn (270673293/625000000) (4395811411/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (401107891/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (26084569/156250000) := imul_nn (401107891/2500000000) (26084569/156250000) hp4 hs4 (by norm_num)
  have hS4 : (1365539117/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (580571029/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1438864999/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3050512051/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp77 rp78 h1 h2
  have hx5r : (91317897713545462413/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (91317897713545462413/4096000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3612187/1048576) (3625445/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1767/512) (6629/1048576) (by norm_num) hx5
  have hc5r : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1901033591/2000000000) := cos_encl2 _ (1767/512) (isub (-9543878667/10000000000) (-1901033591/2000000000) (imul_py (-4762309239/5000000000) (-595276759/625000000) pt115.1 hd5.1 (by norm_num)) (imul_nx (-19260189/10000000000) (19260189/10000000000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746576061/2500000000) := sin_encl2 _ (1767/512) (iadd (-388349079/1250000000) (-746576061/2500000000) (imul_py (-3046578879/10000000000) (-3046517997/10000000000) pt115.2 hd5.1 (by norm_num)) (imul_nx (-60213753/10000000000) (60213753/10000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1901033591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-746576061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1979000187/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3892689239/10000000000) := imul_px (-1979000187/5000000000) (-3892689239/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1288437001/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-244598611/2000000000) := imul_px (-1288437001/10000000000) (-244598611/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-61346107/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-494917047/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1589292997/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (456879749/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (101662640524477618419/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (101662640524477618419/4096000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1565029/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12241/2048) (1819/262144) (by norm_num) hx6
  have hc6r : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388992177/2500000000) := cos_encl2 _ (12241/2048) (isub (2378478677/2500000000) (2388992177/2500000000) (imul_nn (2383706733/2500000000) (2383764121/2500000000) pt116.1 hd6.1 (by norm_num)) (imul_nx (-653507/312500000) (653507/312500000) pt116.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736878943/2500000000) := sin_encl2 _ (12241/2048) (iadd (-307991459/1000000000) (-736878943/2500000000) (imul_py (-3013751459/10000000000) (-3013678903/10000000000) pt116.2 hd6.1 (by norm_num)) (imul_px (-66163131/10000000000) (66163131/10000000000) pt116.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388992177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736878943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3521504927/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1793467113/5000000000) := imul_nn (3521504927/10000000000) (1793467113/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-578039307/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1091001089/10000000000) := imul_px (-578039307/5000000000) (-1091001089/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2294582787/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (649275033/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (433214383/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (736517907/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp83 rp84 h1 h2
  have hx7r : (110408995947196410081/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (110408995947196410081/4096000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (955555/524288) (963421/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (937/512) (3933/524288) (by norm_num) hx7
  have hc7r : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245641761/5000000000) := cos_encl2 _ (937/512) (isub (-2636372791/10000000000) (-1245641761/5000000000) (imul_py (-2563864227/10000000000) (-1281896043/5000000000) pt117.1 hd7.1 (by norm_num)) (imul_px (-18127141/2500000000) (18127141/2500000000) pt117.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (302655523/312500000) := sin_encl2 _ (937/512) (iadd (9646238589/10000000000) (302655523/312500000) (imul_nn (9665471679/10000000000) (4832871823/5000000000) pt117.2 hd7.1 (by norm_num)) (imul_nx (-1923309/1000000000) (1923309/1000000000) pt117.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1245641761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (302655523/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1421229/15625000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-846559821/10000000000) := imul_px (-1421229/15625000) (-846559821/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1638937909/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3341456373/10000000000) := imul_nn (1638937909/5000000000) (3341456373/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1384996227/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1750540311/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3711090201/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (101949357/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp86 rp87 h1 h2
  have hx8r : (117985433633319163839/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (117985433633319163839/4096000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1925339/524288) (1933605/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7537/2048) (4133/524288) (by norm_num) hx8
  have hc8r : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8543662253/10000000000) := cos_encl2 _ (7537/2048) (isub (-8624796723/10000000000) (-8543662253/10000000000) (imul_py (-8584362853/10000000000) (-8584096123/10000000000) pt118.1 hd8.1 (by norm_num)) (imul_nx (-4043387/1000000000) (4043387/1000000000) pt118.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12653429/25000000) := sin_encl2 _ (7537/2048) (iadd (-5196873273/10000000000) (-12653429/25000000) (imul_py (-5129202123/10000000000) (-20516171/40000000) pt118.2 hd8.1 (by norm_num)) (imul_nx (-1353423/200000000) (1353423/200000000) pt118.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8543662253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-12653429/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2766124389/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-168496609/625000000) := imul_px (-2766124389/10000000000) (-168496609/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-833364447/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1597111733/10000000000) := imul_px (-833364447/5000000000) (-1597111733/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-690564081/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-945405433/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2044361307/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2480862547/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp89 rp90 h1 h2
  have hx9r : (31167081323356669719/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (31167081323356669719/1024000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5561151/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10879/2048) (8897/1048576) (by norm_num) hx9
  have hc9r : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5713357137/10000000000) := cos_encl2 _ (10879/2048) (isub (5573061039/10000000000) (5713357137/10000000000) (imul_nn (2821553759/5000000000) (2821655329/5000000000) pt119.1 hd9.1 (by norm_num)) (imul_nx (-70046479/10000000000) (70046479/10000000000) pt119.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8207305983/10000000000) := sin_encl2 _ (10879/2048) (iadd (-8303368333/10000000000) (-8207305983/10000000000) (imul_py (-4127742871/5000000000) (-4127594287/5000000000) pt119.2 hd9.1 (by norm_num)) (imul_px (-47882591/10000000000) (47882591/10000000000) pt119.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5713357137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8207305983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1647354971/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1718067499/10000000000) := imul_nn (1647354971/10000000000) (1718067499/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1248455761/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-485203597/2000000000) := imul_px (-1248455761/5000000000) (-485203597/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (266226809/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (386331033/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-90510043/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (27422281/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp92 rp93 h1 h2
  have hx10r : (13064637559133606829/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (13064637559133606829/409600000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (251629/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1001/2048) (4627/524288) (by norm_num) hx10
  have hc10r : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870551121/10000000000) := cos_encl2 _ (1001/2048) (isub (4393665333/5000000000) (8870551121/10000000000) (imul_nn (8828768977/10000000000) (882911281/1000000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-41438311/10000000000) (41438311/10000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773318081/10000000000) := sin_encl2 _ (1001/2048) (iadd (4617296049/10000000000) (4773318081/10000000000) (imul_nn (2347607819/5000000000) (1173849623/2500000000) pt120.2 hd10.1 (by norm_num)) (imul_px (-77919589/10000000000) (77919589/10000000000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8870551121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773318081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1225008937/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (503623299/2000000000) := imul_nn (1225008937/5000000000) (503623299/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (643679991/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1355019641/10000000000) := imul_nn (643679991/5000000000) (1355019641/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2716244683/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3290778561/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (834809767/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1409864203/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp95 rp96 h1 h2
  have hx11r : (68027089941626803863/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (68027089941626803863/2048000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1887879/1048576) (1907065/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1853/1024) (9593/1048576) (by norm_num) hx11
  have hc11r : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1138063181/5000000000) := cos_encl2 _ (1853/1024) (isub (-1227003069/5000000000) (-1138063181/5000000000) (imul_py (-2365115739/10000000000) (-2365016761/10000000000) pt121.1 hd11.1 (by norm_num)) (imul_px (-88890399/10000000000) (88890399/10000000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737924209/10000000000) := sin_encl2 _ (1853/1024) (iadd (969424261/1000000000) (9737924209/10000000000) (imul_nn (9715880103/10000000000) (2429071679/2500000000) pt121.2 hd11.1 (by norm_num)) (imul_nx (-21637493/10000000000) (21637493/10000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1138063181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9737924209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-661247773/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-300966793/5000000000) := imul_px (-661247773/10000000000) (-300966793/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1281846719/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2623946451/10000000000) := imul_nn (1281846719/5000000000) (2623946451/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (205499691/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (107553799/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (679700641/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2016905327/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp98 rp99 h1 h2
  have hx12r : (140991118402268167557/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (140991118402268167557/4096000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3151733/1048576) (3171467/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6175/2048) (9867/1048576) (by norm_num) hx12
  have hc12r : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907844083/10000000000) := cos_encl2 _ (6175/2048) (isub (-9932018669/10000000000) (-9907844083/10000000000) (imul_py (-396806039/400000000) (-9919711777/10000000000) pt122.1 hd12.1 (by norm_num)) (imul_px (-5933847/5000000000) (5933847/5000000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1354539433/10000000000) := sin_encl2 _ (6175/2048) (iadd (1167788247/10000000000) (1354539433/10000000000) (imul_nn (1261135921/10000000000) (1261191759/10000000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-46673837/5000000000) (46673837/5000000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9907844083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1354539433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-510376289/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1248361947/5000000000) := imul_px (-510376289/2000000000) (-1248361947/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (294276413/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (87007087/2500000000) := imul_nn (294276413/10000000000) (87007087/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-99376907/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (192121081/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1846389809/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2190919501/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp101 rp102 h1 h2
  have hx13r : (145532661592956926661/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (145532661592956926661/4096000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2156983/524288) (2167369/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4223/1024) (5193/524288) (by norm_num) hx13
  have hc13r : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093471141/2000000000) := cos_encl2 _ (4223/1024) (isub (-2816207459/5000000000) (-1093471141/2000000000) (imul_py (-1110004287/2000000000) (-1387437297/2500000000) pt123.1 hd13.1 (by norm_num)) (imul_nx (-82393483/10000000000) (82393483/10000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263108927/10000000000) := sin_encl2 _ (4223/1024) (iadd (-1674692273/2000000000) (-8263108927/10000000000) (imul_py (-8318489171/10000000000) (-8318081121/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_nx (-27486097/5000000000) (27486097/5000000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1093471141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8263108927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1385182913/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1317912637/10000000000) := imul_px (-1385182913/10000000000) (-1317912637/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-102964499/500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-995916149/5000000000) := imul_px (-102964499/500000000) (-995916149/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-235258431/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-281447889/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (816744819/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (149375419/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (1871718422812336281/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (1871718422812336281/51200000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2695209/524288) (2705879/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10549/2048) (5335/524288) (by norm_num) hx14
  have hc14r : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (271116099/625000000) := cos_encl2 _ (10549/2048) (isub (4153377361/10000000000) (271116099/625000000) (imul_nn (2122753783/5000000000) (4245727379/10000000000) pt124.1 hd14.1 (by norm_num)) (imul_nx (-18426041/2000000000) (18426041/2000000000) pt124.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90102663/100000000) := sin_encl2 _ (10549/2048) (iadd (-4548570793/5000000000) (-90102663/100000000) (imul_py (-2263484579/2500000000) (-905346957/1000000000) pt124.2 hd14.1 (by norm_num)) (imul_px (-4320327/1000000000) (4320327/1000000000) pt124.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (271116099/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-90102663/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (960855897/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (512220257/5000000000) := imul_nn (960855897/10000000000) (512220257/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2148406263/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2084464463/10000000000) := imul_px (-2148406263/10000000000) (-2084464463/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-921211551/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-50675521/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-4119333/80000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (305542241/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp107 rp108 h1 h2
  have hx15r : (153652060360285015269/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (153652060360285015269/4096000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6392729/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12507/2048) (10855/1048576) (by norm_num) hx15
  have hc15r : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465807459/2500000000) := cos_encl2 _ (12507/2048) (isub (614149957/625000000) (2465807459/2500000000) (imul_nn (9844550807/10000000000) (9845078341/10000000000) pt125.1 hd15.1 (by norm_num)) (imul_nx (-3630299/2000000000) (3630299/2000000000) pt125.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651394431/10000000000) := sin_encl2 _ (12507/2048) (iadd (-927661771/5000000000) (-1651394431/10000000000) (imul_py (-438351491/2500000000) (-1753312009/10000000000) pt125.2 hd15.1 (by norm_num)) (imul_px (-50958789/5000000000) (50958789/5000000000) pt125.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2465807459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651394431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2187918007/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2243078997/10000000000) := imul_nn (2187918007/10000000000) (2243078997/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-421934533/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-367694767/10000000000) := imul_px (-421934533/10000000000) (-367694767/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (158338307/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (428345591/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-468425579/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-31076263/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp110 rp111 h1 h2
  have hx16r : (78656955755554828119/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (78656955755554828119/2048000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (741973/1048576) (764331/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1471/2048) (11179/1048576) (by norm_num) hx16
  have hc16r : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7599666283/10000000000) := cos_encl2 _ (1471/2048) (isub (7458921591/10000000000) (7599666283/10000000000) (imul_nn (3764539993/5000000000) (470594243/625000000) pt126.1 hd16.1 (by norm_num)) (imul_px (-14031679/2000000000) (14031679/2000000000) pt126.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330520647/5000000000) := sin_encl2 _ (1471/2048) (iadd (1300024251/2000000000) (3330520647/5000000000) (imul_nn (3290197141/5000000000) (6580768267/10000000000) pt126.2 hd16.1 (by norm_num)) (imul_px (-80273027/10000000000) (80273027/10000000000) pt126.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7599666283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3330520647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (320475907/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1668367319/10000000000) := imul_nn (320475907/2000000000) (1668367319/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (279280621/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (731154711/5000000000) := imul_nn (279280621/2000000000) (731154711/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2869085991/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1905047637/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (459551947/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (43754903/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp128 rp129 h1 h2
  have hx17r : (40188422982088076241/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (40188422982088076241/1024000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (811265/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3191/2048) (5631/524288) (by norm_num) hx17
  have hc17r : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (234299327/10000000000) := cos_encl2 _ (3191/2048) (isub (195037/100000000) (234299327/10000000000) (imul_nn (126897853/10000000000) (63452587/5000000000) pt127.1 hd17.1 (by norm_num)) (imul_px (-107394153/10000000000) (107394153/10000000000) pt127.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (250013943/250000000) := sin_encl2 _ (3191/2048) (iadd (9997255001/10000000000) (250013943/250000000) (imul_nn (9998617999/10000000000) (4999597361/5000000000) pt127.2 hd17.1 (by norm_num)) (imul_px (-681499/5000000000) (681499/5000000000) pt127.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (195037/100000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (234299327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997255001/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (250013943/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (405137/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (12439693/2500000000) := imul_nn (405137/1000000000) (12439693/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2076661803/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123845051/10000000000) := imul_nn (2076661803/10000000000) (2123845051/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2873137361/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1929927023/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2028971/8000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3524001947/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-349799273/2000000000) (-1279443981/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (35132380849/10000000000) (48842185189/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (6887329/1000000000) (211474781/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (16726128887/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (12102160083/2500000000) := iadd (16726128887/5000000000) (12102160083/2500000000) (iadd (8345846121/2500000000) (5945342651/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1591981843/400000000) (13374262341/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1596813383/10000000000) (-225881537/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (35303250651/10000000000) (36105365867/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4823587893/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (154614157/78125000) := isub (4823587893/10000000000) (154614157/78125000) (isub (255805961/62500000) (55093862747/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-44037/19531250) (-14433/80000000) hM hr17 (by norm_num)
  have u2 := imul_nn (7191632937/2500000000) (14718101019/5000000000) hT hi17 (by norm_num)
  have hY := iadd (7185996201/2500000000) (29434397913/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14030193/2500000000) (689649777/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-962367289/10000000000) (-924763459/10000000000) hM hi17 (by norm_num)
  have hYI := isub (980884231/10000000000) (826008533/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384694305897/2000000000) (-48032401219/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (12986526489/10000000000) (1894903183/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-9570958129/10000000000) (-778388117/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2696862351/10000000000) (1609792299/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-3437047889/5000000000) (2441196481/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2630661/5000000000) (15086089/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-6383055451/156250000) (-398988211671/10000000000) hw hi17 (by norm_num)
  have hZI := isub (398993472993/10000000000) (408590979309/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18701362269/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1702430729/500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5953429717/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (21303066939/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18701362269/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5953429717/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (28385/2048) (1781511/8388608) (18701362269/10000000000) (5953429717/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp130 rp131 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt67.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt67.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt67.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt67.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6708016703/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6665488073/10000000000) := imul_px (-6708016703/10000000000) (-6665488073/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1198723241/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-578308759/5000000000) := imul_px (-1198723241/10000000000) (-578308759/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3291983297/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3334511927/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1198723241/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-578308759/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp132 rp133 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt70.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt70.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt70.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt70.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4798921273/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-189428599/400000000) := imul_px (-4798921273/10000000000) (-189428599/400000000) hp3 hc3 (by norm_num)
  have hi3 : (506711903/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2596937689/10000000000) := imul_nn (506711903/2000000000) (2596937689/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-188367247/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-175150381/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (667418137/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1440320171/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp134 rp135 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt73.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt73.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt73.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt73.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4300784799/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2182272931/5000000000) := imul_nn (4300784799/10000000000) (2182272931/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (771666439/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1606557591/10000000000) := imul_nn (771666439/5000000000) (1606557591/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2793846823/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1481671407/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (44971393/156250000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1523438881/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp136 rp137 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt76.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt76.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt76.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt76.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1961575623/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1929566103/5000000000) := imul_px (-1961575623/5000000000) (-1929566103/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-306155183/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-580305823/5000000000) := imul_px (-306155183/2500000000) (-580305823/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1129304423/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-55986837/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (82677421/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (471566529/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp138 rp139 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt79.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt79.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt79.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt79.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3457354431/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (880615169/2500000000) := imul_nn (3457354431/10000000000) (880615169/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-37080309/312500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1121490851/10000000000) := imul_px (-37080309/312500000) (-1121490851/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (291006251/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (656667821/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (116744633/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (152955053/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp140 rp141 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt82.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt82.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt82.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt82.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-33920379/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-196491337/2500000000) := imul_px (-33920379/400000000) (-196491337/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3240933661/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3303154247/10000000000) := imul_nn (3240933661/10000000000) (3303154247/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1480040533/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (115044121/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3707912193/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (508491189/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp142 rp143 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt85.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt85.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt85.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt85.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-686587509/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-267720989/1000000000) := imul_px (-686587509/2500000000) (-267720989/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-399463599/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-47782609/312500000) := imul_px (-399463599/2500000000) (-47782609/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-1266309503/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-418251977/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2110057797/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (317360753/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp144 rp145 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt88.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt88.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt88.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt88.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1579111937/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1648250839/10000000000) := imul_nn (1579111937/10000000000) (1648250839/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2481380971/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2412002489/10000000000) := imul_px (-2481380971/10000000000) (-2412002489/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (156401217/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (162349377/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-185661587/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (25376707/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp146 rp147 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt91.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt91.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt91.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt91.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (121408343/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1247509967/5000000000) := imul_nn (121408343/500000000) (1247509967/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (122241043/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1289105813/10000000000) := imul_nn (122241043/1000000000) (1289105813/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1370484647/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3306766819/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (106385907/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (353997337/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt94.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt94.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt94.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt94.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-602762623/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-272401303/5000000000) := imul_px (-602762623/10000000000) (-272401303/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2527161247/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (646437377/2500000000) := imul_nn (2527161247/10000000000) (646437377/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2138206671/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2761964213/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3378248503/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (500217357/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp150 rp151 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt97.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt97.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt97.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt97.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-249684751/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2441813243/10000000000) := imul_px (-249684751/1000000000) (-2441813243/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (167363491/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (389409257/10000000000) := imul_nn (167363491/5000000000) (389409257/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-358640839/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (32015097/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (742595097/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4391148113/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp152 rp153 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt100.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt100.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt100.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt100.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1395353807/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-83077129/625000000) := imul_px (-1395353807/10000000000) (-83077129/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-1992950377/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1926645209/10000000000) := imul_px (-1992950377/10000000000) (-1926645209/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-876997323/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-504541547/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (430006277/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (308062863/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp154 rp155 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt103.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt103.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt103.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt103.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (449848293/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (12021271/125000000) := imul_nn (449848293/5000000000) (12021271/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-2123422143/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-412230673/2000000000) := imul_px (-2123422143/10000000000) (-412230673/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-42714903/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-23690707/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-80679407/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (403349539/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp156 rp157 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt106.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt106.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt106.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt106.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (66667679/312500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1094062301/5000000000) := imul_nn (66667679/312500000) (1094062301/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-57238817/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-403984327/10000000000) := imul_px (-57238817/1250000000) (-403984327/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (319766917/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (535185797/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-861307571/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-158697/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-953299701/10000000000) (-69949013/1250000000) hM hS15 (by norm_num)
  have e2 := imul_px (-2982771623/2500000000) (-4394233/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (200003037/62500000) (3282186903/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (19116099727/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (1612674423/500000000) := iadd (19116099727/10000000000) (1612674423/500000000) (iadd (-12884386193/10000000000) (-56838057/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8854171059/5000000000) (29654205993/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (277719/10000000000) (95887757/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-171716451/250000000) (-1211952981/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (4676911199/2000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (18261293157/5000000000) := isub (4676911199/2000000000) (18261293157/5000000000) (isub (1732479109/1000000000) (14826964137/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-974399237/10000000000) (-466673753/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-6343111793/10000000000) (-2796526271/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-731751103/1000000000) (-407900003/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29535865161/10000000000) (30310547313/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (176743143/10000000000) (101956643/5000000000) hM hi15 (by norm_num)
  have hYI := isub (46931123/16000000) (3013380417/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-48034140721/250000000) (-383838258743/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15142669677/10000000000) (17315368653/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-420418740191/10000000000) (-102358423287/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-31715559/400000000) (-611740121/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-210605814583/5000000000) (-410045433269/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3230485251/10000000000) (757763683/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (77532320317/10000000000) (5498834781/625000000) hw hi15 (by norm_num)
  have hZI := isub (-16950174249/2000000000) (-36871750951/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2504904393/1250000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (33634213791/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (980851967/1250000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (670216383/312500000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2504904393/1250000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (980851967/1250000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (71/128) (9/16) (56739/4096) (933893/4194304) (2504904393/1250000000) (980851967/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56739/4096) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56739/4096) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp130 rp131 h1 h2
  have hx2r : (19664238938868947673/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (19664238938868947673/2048000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (869923/262144) (871389/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3401/1024) (733/262144) (by norm_num) hx2
  have hc2r : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9833943903/10000000000) := cos_encl2 _ (3401/1024) (isub (-4921988809/5000000000) (-9833943903/10000000000) (imul_py (-9838979993/10000000000) (-1229867691/1250000000) pt112.1 hd2.1 (by norm_num)) (imul_nx (-39981/80000000) (39981/80000000) pt112.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-175979031/1000000000) := sin_encl2 _ (3401/1024) (iadd (-1814820283/10000000000) (-175979031/1000000000) (imul_py (-1787308791/10000000000) (-893650901/5000000000) pt112.2 hd2.1 (by norm_num)) (imul_nx (-6877873/2500000000) (6877873/2500000000) pt112.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4921988809/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9833943903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1814820283/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-175979031/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6701825933/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-665883483/1000000000) := imul_px (-6701825933/10000000000) (-665883483/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-308884531/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-297900647/2500000000) := imul_px (-308884531/2500000000) (-297900647/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3298174067/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (334116517/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-308884531/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-297900647/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp132 rp133 h1 h2
  have hx3r : (31167081323343506271/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (31167081323343506271/2048000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2780749/1048576) (2789811/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (85/32) (4531/1048576) (by norm_num) hx3
  have hc3r : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412455247/5000000000) := cos_encl2 _ (85/32) (isub (-8865309913/10000000000) (-4412455247/5000000000) (imul_py (-8845151493/10000000000) (-4422534457/5000000000) pt113.1 hd3.1 (by norm_num)) (imul_px (-1007921/500000000) (1007921/500000000) pt113.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2351667731/5000000000) := sin_encl2 _ (85/32) (iadd (4626850367/10000000000) (2351667731/5000000000) (imul_nn (4665071137/10000000000) (1166278673/2500000000) pt113.2 hd3.1 (by norm_num)) (imul_nx (-3822077/1000000000) (3822077/1000000000) pt113.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8865309913/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4412455247/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4626850367/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2351667731/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4819931433/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-237848001/500000000) := imul_px (-4819931433/10000000000) (-237848001/500000000) hp3 hc3 (by norm_num)
  have hi3 : (623511769/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (639282627/2500000000) := imul_nn (623511769/2500000000) (639282627/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-760878683/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-28315897/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (157313619/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17069099/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp134 rp135 h1 h2
  have hx4r : (39328477877764278981/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (39328477877764278981/2048000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (370645/1048576) (381995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (735/2048) (5675/1048576) (by norm_num) hx4
  have hc4r : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9381893279/10000000000) := cos_encl2 _ (735/2048) (isub (2335934519/2500000000) (9381893279/10000000000) (imul_nn (1872549423/2000000000) (117036053/125000000) pt114.1 hd4.1 (by norm_num)) (imul_px (-19009039/10000000000) (19009039/10000000000) pt114.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (222687117/625000000) := sin_encl2 _ (735/2048) (iadd (692319333/2000000000) (222687117/625000000) (imul_nn (878067387/2500000000) (3512320989/10000000000) pt114.2 hd4.1 (by norm_num)) (imul_px (-50672883/10000000000) (50672883/10000000000) pt114.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2335934519/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9381893279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (692319333/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (222687117/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4284121431/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2174230109/5000000000) := imul_nn (4284121431/10000000000) (2174230109/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (793574281/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (165142969/1000000000) := imul_nn (793574281/5000000000) (165142969/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (552472813/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (366583171/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1422828757/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (301695761/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp136 rp137 h1 h2
  have hx5r : (91317897713545462413/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (91317897713545462413/4096000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3612187/1048576) (3625445/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1767/512) (6629/1048576) (by norm_num) hx5
  have hc5r : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1901033591/2000000000) := cos_encl2 _ (1767/512) (isub (-9543878667/10000000000) (-1901033591/2000000000) (imul_py (-4762309239/5000000000) (-595276759/625000000) pt115.1 hd5.1 (by norm_num)) (imul_nx (-19260189/10000000000) (19260189/10000000000) pt115.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-746576061/2500000000) := sin_encl2 _ (1767/512) (iadd (-388349079/1250000000) (-746576061/2500000000) (imul_py (-3046578879/10000000000) (-3046517997/10000000000) pt115.2 hd5.1 (by norm_num)) (imul_nx (-60213753/10000000000) (60213753/10000000000) pt115.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9543878667/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1901033591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-388349079/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-746576061/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-977136359/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3844049603/10000000000) := imul_px (-977136359/2500000000) (-3844049603/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-127233807/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-301927901/2500000000) := imul_px (-127233807/1000000000) (-301927901/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1146181371/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-182276847/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (393329861/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (904623003/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp138 rp139 h1 h2
  have hx6r : (101662640524477618419/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (101662640524477618419/4096000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1565029/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12241/2048) (1819/262144) (by norm_num) hx6
  have hc6r : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388992177/2500000000) := cos_encl2 _ (12241/2048) (isub (2378478677/2500000000) (2388992177/2500000000) (imul_nn (2383706733/2500000000) (2383764121/2500000000) pt116.1 hd6.1 (by norm_num)) (imul_nx (-653507/312500000) (653507/312500000) pt116.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-736878943/2500000000) := sin_encl2 _ (12241/2048) (iadd (-307991459/1000000000) (-736878943/2500000000) (imul_py (-3013751459/10000000000) (-3013678903/10000000000) pt116.2 hd6.1 (by norm_num)) (imul_px (-66163131/10000000000) (66163131/10000000000) pt116.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2378478677/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (2388992177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-307991459/1000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-736878943/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3472554007/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (442134219/1250000000) := imul_nn (3472554007/10000000000) (442134219/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-2226579/19531250) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-537917777/5000000000) := imul_px (-2226579/19531250) (-537917777/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (581593159/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2625689517/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (108327749/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (183352613/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp140 rp141 h1 h2
  have hx7r : (110408995947196410081/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (110408995947196410081/4096000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (955555/524288) (963421/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (937/512) (3933/524288) (by norm_num) hx7
  have hc7r : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1245641761/5000000000) := cos_encl2 _ (937/512) (isub (-2636372791/10000000000) (-1245641761/5000000000) (imul_py (-2563864227/10000000000) (-1281896043/5000000000) pt117.1 hd7.1 (by norm_num)) (imul_px (-18127141/2500000000) (18127141/2500000000) pt117.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (302655523/312500000) := sin_encl2 _ (937/512) (iadd (9646238589/10000000000) (302655523/312500000) (imul_nn (9665471679/10000000000) (4832871823/5000000000) pt117.2 hd7.1 (by norm_num)) (imul_nx (-1923309/1000000000) (1923309/1000000000) pt117.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2636372791/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1245641761/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9646238589/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (302655523/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-223965801/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-26055857/312500000) := imul_px (-223965801/2500000000) (-26055857/312500000) hp7 hc7 (by norm_num)
  have hi7 : (645684231/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (658208453/2000000000) := imul_nn (645684231/2000000000) (658208453/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (178813679/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1791902093/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3661732151/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4024452717/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp142 rp143 h1 h2
  have hx8r : (117985433633319163839/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (117985433633319163839/4096000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1925339/524288) (1933605/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7537/2048) (4133/524288) (by norm_num) hx8
  have hc8r : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8543662253/10000000000) := cos_encl2 _ (7537/2048) (isub (-8624796723/10000000000) (-8543662253/10000000000) (imul_py (-8584362853/10000000000) (-8584096123/10000000000) pt118.1 hd8.1 (by norm_num)) (imul_nx (-4043387/1000000000) (4043387/1000000000) pt118.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-12653429/25000000) := sin_encl2 _ (7537/2048) (iadd (-5196873273/10000000000) (-12653429/25000000) (imul_py (-5129202123/10000000000) (-20516171/40000000) pt118.2 hd8.1 (by norm_num)) (imul_nx (-1353423/200000000) (1353423/200000000) pt118.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8624796723/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8543662253/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5196873273/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-12653429/25000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-340193779/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2652502313/10000000000) := imul_px (-340193779/1250000000) (-2652502313/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-819935363/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-314275061/2000000000) := imul_px (-819935363/5000000000) (-314275061/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1613801/12500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-43030011/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (80874457/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (613269353/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp144 rp145 h1 h2
  have hx9r : (31167081323356669719/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (31167081323356669719/1024000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5561151/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10879/2048) (8897/1048576) (by norm_num) hx9
  have hc9r : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5713357137/10000000000) := cos_encl2 _ (10879/2048) (isub (5573061039/10000000000) (5713357137/10000000000) (imul_nn (2821553759/5000000000) (2821655329/5000000000) pt119.1 hd9.1 (by norm_num)) (imul_nx (-70046479/10000000000) (70046479/10000000000) pt119.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8207305983/10000000000) := sin_encl2 _ (10879/2048) (iadd (-8303368333/10000000000) (-8207305983/10000000000) (imul_py (-4127742871/5000000000) (-4127594287/5000000000) pt119.2 hd9.1 (by norm_num)) (imul_px (-47882591/10000000000) (47882591/10000000000) pt119.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5573061039/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5713357137/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8303368333/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8207305983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (404829489/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (422206787/2500000000) := imul_nn (404829489/2500000000) (422206787/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-245441577/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1192364291/5000000000) := imul_px (-245441577/1000000000) (-1192364291/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (82069289/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (51764183/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-86510869/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6834883/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp146 rp147 h1 h2
  have hx10r : (13064637559133606829/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (13064637559133606829/409600000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (251629/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1001/2048) (4627/524288) (by norm_num) hx10
  have hc10r : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8870551121/10000000000) := cos_encl2 _ (1001/2048) (isub (4393665333/5000000000) (8870551121/10000000000) (imul_nn (8828768977/10000000000) (882911281/1000000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-41438311/10000000000) (41438311/10000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773318081/10000000000) := sin_encl2 _ (1001/2048) (iadd (4617296049/10000000000) (4773318081/10000000000) (imul_nn (2347607819/5000000000) (1173849623/2500000000) pt120.2 hd10.1 (by norm_num)) (imul_px (-77919589/10000000000) (77919589/10000000000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4393665333/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8870551121/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4617296049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773318081/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2406338431/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (9661029/39062500) := imul_nn (2406338431/10000000000) (9661029/39062500) hp10 hc10 (by norm_num)
  have hi10 : (1264408653/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1330862303/10000000000) := imul_nn (1264408653/10000000000) (1330862303/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2734615587/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (206340647/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (207963577/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1399211133/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (68027089941626803863/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (68027089941626803863/2048000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1887879/1048576) (1907065/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1853/1024) (9593/1048576) (by norm_num) hx11
  have hc11r : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1138063181/5000000000) := cos_encl2 _ (1853/1024) (isub (-1227003069/5000000000) (-1138063181/5000000000) (imul_py (-2365115739/10000000000) (-2365016761/10000000000) pt121.1 hd11.1 (by norm_num)) (imul_px (-88890399/10000000000) (88890399/10000000000) pt121.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9737924209/10000000000) := sin_encl2 _ (1853/1024) (iadd (969424261/1000000000) (9737924209/10000000000) (imul_nn (9715880103/10000000000) (2429071679/2500000000) pt121.2 hd11.1 (by norm_num)) (imul_nx (-21637493/10000000000) (21637493/10000000000) pt121.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1227003069/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1138063181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (969424261/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9737924209/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16224389/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-5907623/100000000) := imul_px (-16224389/250000000) (-5907623/100000000) hp11 hc11 (by norm_num)
  have hi11 : (2516113851/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (257524817/1000000000) := imul_nn (2516113851/10000000000) (257524817/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2085640027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (677672013/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3347968159/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3974459303/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp150 rp151 h1 h2
  have hx12r : (140991118402268167557/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (140991118402268167557/4096000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3151733/1048576) (3171467/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6175/2048) (9867/1048576) (by norm_num) hx12
  have hc12r : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9907844083/10000000000) := cos_encl2 _ (6175/2048) (isub (-9932018669/10000000000) (-9907844083/10000000000) (imul_py (-396806039/400000000) (-9919711777/10000000000) pt122.1 hd12.1 (by norm_num)) (imul_px (-5933847/5000000000) (5933847/5000000000) pt122.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1354539433/10000000000) := sin_encl2 _ (6175/2048) (iadd (1167788247/10000000000) (1354539433/10000000000) (imul_nn (1261135921/10000000000) (1261191759/10000000000) pt122.2 hd12.1 (by norm_num)) (imul_nx (-46673837/5000000000) (46673837/5000000000) pt122.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9932018669/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9907844083/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1167788247/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1354539433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1251409361/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-612180483/2500000000) := imul_px (-1251409361/5000000000) (-612180483/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (14430933/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (341337121/10000000000) := imul_nn (14430933/500000000) (341337121/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-83435739/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (6549153/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3636586819/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (539474553/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp152 rp153 h1 h2
  have hx13r : (145532661592956926661/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (145532661592956926661/4096000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2156983/524288) (2167369/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4223/1024) (5193/524288) (by norm_num) hx13
  have hc13r : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093471141/2000000000) := cos_encl2 _ (4223/1024) (isub (-2816207459/5000000000) (-1093471141/2000000000) (imul_py (-1110004287/2000000000) (-1387437297/2500000000) pt123.1 hd13.1 (by norm_num)) (imul_nx (-82393483/10000000000) (82393483/10000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8263108927/10000000000) := sin_encl2 _ (4223/1024) (iadd (-1674692273/2000000000) (-8263108927/10000000000) (imul_py (-8318489171/10000000000) (-8318081121/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_nx (-27486097/5000000000) (27486097/5000000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2816207459/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1093471141/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1674692273/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8263108927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1357702037/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1291766323/10000000000) := imul_px (-1357702037/10000000000) (-1291766323/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2018435381/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1952315967/10000000000) := imul_px (-2018435381/10000000000) (-1952315967/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-443720183/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1029800203/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (809075719/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2363480457/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp154 rp155 h1 h2
  have hx14r : (1871718422812336281/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (1871718422812336281/51200000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2695209/524288) (2705879/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10549/2048) (5335/524288) (by norm_num) hx14
  have hc14r : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (271116099/625000000) := cos_encl2 _ (10549/2048) (isub (4153377361/10000000000) (271116099/625000000) (imul_nn (2122753783/5000000000) (4245727379/10000000000) pt124.1 hd14.1 (by norm_num)) (imul_nx (-18426041/2000000000) (18426041/2000000000) pt124.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90102663/100000000) := sin_encl2 _ (10549/2048) (iadd (-4548570793/5000000000) (-90102663/100000000) (imul_py (-2263484579/2500000000) (-905346957/1000000000) pt124.2 hd14.1 (by norm_num)) (imul_px (-4320327/1000000000) (4320327/1000000000) pt124.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4153377361/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (271116099/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4548570793/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-90102663/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (941248109/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1003535449/10000000000) := imul_nn (941248109/10000000000) (1003535449/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-526141297/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-102096383/500000000) := imul_px (-526141297/2500000000) (-102096383/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-833632623/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-13132377/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-389131/8000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (321552797/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp156 rp157 h1 h2
  have hx15r : (153652060360285015269/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (153652060360285015269/4096000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6392729/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12507/2048) (10855/1048576) (by norm_num) hx15
  have hc15r : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465807459/2500000000) := cos_encl2 _ (12507/2048) (isub (614149957/625000000) (2465807459/2500000000) (imul_nn (9844550807/10000000000) (9845078341/10000000000) pt125.1 hd15.1 (by norm_num)) (imul_nx (-3630299/2000000000) (3630299/2000000000) pt125.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651394431/10000000000) := sin_encl2 _ (12507/2048) (iadd (-927661771/5000000000) (-1651394431/10000000000) (imul_py (-438351491/2500000000) (-1753312009/10000000000) pt125.2 hd15.1 (by norm_num)) (imul_px (-50958789/5000000000) (50958789/5000000000) pt125.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (614149957/625000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2465807459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-927661771/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651394431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (214211517/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2196121527/10000000000) := imul_nn (214211517/1000000000) (2196121527/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-82620319/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-89999321/2500000000) := imul_px (-82620319/2000000000) (-89999321/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1308482547/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2169856773/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-179903069/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-38444487/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp158 rp159 h1 h2
  have hx16r : (78656955755554828119/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (78656955755554828119/2048000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (741973/1048576) (764331/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1471/2048) (11179/1048576) (by norm_num) hx16
  have hc16r : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7599666283/10000000000) := cos_encl2 _ (1471/2048) (isub (7458921591/10000000000) (7599666283/10000000000) (imul_nn (3764539993/5000000000) (470594243/625000000) pt126.1 hd16.1 (by norm_num)) (imul_px (-14031679/2000000000) (14031679/2000000000) pt126.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3330520647/5000000000) := sin_encl2 _ (1471/2048) (iadd (1300024251/2000000000) (3330520647/5000000000) (imul_nn (3290197141/5000000000) (6580768267/10000000000) pt126.2 hd16.1 (by norm_num)) (imul_px (-80273027/10000000000) (80273027/10000000000) pt126.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7458921591/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7599666283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1300024251/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3330520647/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1568044129/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (816308797/5000000000) := imul_nn (1568044129/10000000000) (816308797/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1366481313/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1430975099/10000000000) := imul_nn (1366481313/10000000000) (1430975099/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (719131669/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3802474367/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (29185373/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (348132653/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1693289367/10000000000) (-62924021/500000000) hM hS16 (by norm_num)
  have e2 := imul_nn (6468550307/10000000000) (9650141949/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1568044129/625000000) (816308797/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (7465991751/2500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (22081842491/5000000000) := iadd (7465991751/2500000000) (22081842491/5000000000) (iadd (238763047/500000000) (9020901739/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19923247933/5000000000) (26350887429/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-620111289/10000000000) (-204297611/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (1366481313/625000000) (1430975099/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17155191893/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (31458185139/10000000000) := isub (17155191893/10000000000) (31458185139/10000000000) (isub (40050793477/10000000000) (53321886147/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-727025023/10000000000) (-343009653/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (2366112769/1250000000) (38736561/19531250) hT hi16 (by norm_num)
  have hY := iadd (18201877129/10000000000) (9573549963/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (868840389/400000000) (5656964161/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-637231099/10000000000) (-298917787/5000000000) hM hi16 (by norm_num)
  have hYI := isub (22318845299/10000000000) (23265087743/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923462984563/10000000000) (-960643751919/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1515094757/1000000000) (8662414551/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-314027951001/10000000000) (-301266359051/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (16174599/78125000) (38736561/156250000) hwi hi16 (by norm_num)
  have hZ := iadd (-311957602329/10000000000) (-298787219147/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1187867719/5000000000) (2828482081/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-68810690869/2500000000) (-262540347089/10000000000) hw hi16 (by norm_num)
  have hZI := isub (264916082527/10000000000) (278071245557/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9332818931/5000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (6701312597/2000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1725604821/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (5436762557/2500000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9332818931/5000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1725604821/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (71/128) (9/16) (28385/2048) (225263/1048576) (9332818931/5000000000) (1725604821/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c40
end EM

#print axioms EM.RB2_G4x_c40.tile0
#print axioms EM.RB2_G4x_c40.tile1
#print axioms EM.RB2_G4x_c40.tile2
#print axioms EM.RB2_G4x_c40.tile3
#print axioms EM.RB2_G4x_c40.tile4
#print axioms EM.RB2_G4x_c40.tile5
