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
namespace RB2_G4x_c41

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

theorem pt0 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4441785209/5000000000) ≤ Real.cos (5457/2048) ∧ Real.cos (5457/2048) ≤ (-8883570417/10000000000)) ∧ ((4591533147/10000000000) ≤ Real.sin (5457/2048) ∧ Real.sin (5457/2048) ≤ (1147883287/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4662307373/5000000000) ≤ Real.cos (757/2048) ∧ Real.cos (757/2048) ≤ (9324614747/10000000000)) ∧ ((1806347131/5000000000) ≤ Real.sin (757/2048) ∧ Real.sin (757/2048) ≤ (3612694263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4744131601/5000000000) ≤ Real.cos (1773/512) ∧ Real.cos (1773/512) ≤ (-9488263201/10000000000)) ∧ ((-1578991879/5000000000) ≤ Real.sin (1773/512) ∧ Real.sin (1773/512) ≤ (-3157983757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((95753677/100000000) ≤ Real.cos (12269/2048) ∧ Real.cos (12269/2048) ≤ (9575367701/10000000000)) ∧ ((-1441555879/5000000000) ≤ Real.sin (12269/2048) ∧ Real.sin (12269/2048) ≤ (-2883111757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-1062896807/1250000000) ≤ Real.cos (7569/2048) ∧ Real.cos (7569/2048) ≤ (-1700634891/2000000000)) ∧ ((-210508049/400000000) ≤ Real.sin (7569/2048) ∧ Real.sin (7569/2048) ≤ (-657837653/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((288979033/500000000) ≤ Real.cos (10913/2048) ∧ Real.cos (10913/2048) ≤ (5779580661/10000000000)) ∧ ((-4080332321/5000000000) ≤ Real.sin (10913/2048) ∧ Real.sin (10913/2048) ≤ (-8160664641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8745216737/10000000000) ≤ Real.cos (1037/2048) ∧ Real.cos (1037/2048) ≤ (4372608369/5000000000)) ∧ ((4849864349/10000000000) ≤ Real.sin (1037/2048) ∧ Real.sin (1037/2048) ≤ (96997287/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9942367717/10000000000) ≤ Real.cos (3107/1024) ∧ Real.cos (3107/1024) ≤ (-2485591929/2500000000)) ∧ ((536032691/5000000000) ≤ Real.sin (3107/1024) ∧ Real.sin (3107/1024) ≤ (1072065383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1346625681/2500000000) ≤ Real.cos (4243/1024) ∧ Real.cos (4243/1024) ≤ (-5386502723/10000000000)) ∧ ((-52658091/62500000) ≤ Real.sin (4243/1024) ∧ Real.sin (4243/1024) ≤ (-8425294559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9878964139/10000000000) ≤ Real.cos (12549/2048) ∧ Real.cos (12549/2048) ≤ (493948207/500000000)) ∧ ((-1551150393/10000000000) ≤ Real.sin (12549/2048) ∧ Real.sin (12549/2048) ≤ (-193893799/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7389688033/10000000000) ≤ Real.cos (757/1024) ∧ Real.cos (757/1024) ≤ (3694844017/5000000000)) ∧ ((3368698219/5000000000) ≤ Real.sin (757/1024) ∧ Real.sin (757/1024) ≤ (6737396439/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-87934037/10000000000) ≤ Real.cos (3235/2048) ∧ Real.cos (3235/2048) ≤ (-21983509/2500000000)) ∧ ((2499903343/2500000000) ≤ Real.sin (3235/2048) ∧ Real.sin (3235/2048) ≤ (9999613373/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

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

theorem rp64 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-9935342131/10000000000) ≤ Real.cos (6667/2048) ∧ Real.cos (6667/2048) ≤ (-993534213/1000000000)) ∧ ((-14191639/125000000) ≤ Real.sin (6667/2048) ∧ Real.sin (6667/2048) ≤ (-1135331119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-1039130063/1250000000) ≤ Real.cos (5227/2048) ∧ Real.cos (5227/2048) ≤ (-8313040503/10000000000)) ∧ ((5558179341/10000000000) ≤ Real.sin (5227/2048) ∧ Real.sin (5227/2048) ≤ (2779089671/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((1948228443/2000000000) ≤ Real.cos (467/2048) ∧ Real.cos (467/2048) ≤ (1217642777/1250000000)) ∧ ((2260563721/10000000000) ≤ Real.sin (467/2048) ∧ Real.sin (467/2048) ≤ (1130281861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((8890327551/10000000000) ≤ Real.cos (5947/1024) ∧ Real.cos (5947/1024) ≤ (17363921/19531250)) ∧ ((-4578435981/10000000000) ≤ Real.sin (5947/1024) ∧ Real.sin (5947/1024) ≤ (-228921799/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-588844327/625000000) ≤ Real.cos (3567/1024) ∧ Real.cos (3567/1024) ≤ (-9421509231/10000000000)) ∧ ((-3351889587/10000000000) ≤ Real.sin (3567/1024) ∧ Real.sin (3567/1024) ≤ (-1675944793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((3821328481/10000000000) ≤ Real.cos (5227/1024) ∧ Real.cos (5227/1024) ≤ (1910664241/5000000000)) ∧ ((-9241073999/10000000000) ≤ Real.sin (5227/1024) ∧ Real.sin (5227/1024) ≤ (-4620536999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((9635047287/10000000000) ≤ Real.cos (555/2048) ∧ Real.cos (555/2048) ≤ (1204380911/1250000000)) ∧ ((2676913103/10000000000) ≤ Real.sin (555/2048) ∧ Real.sin (555/2048) ≤ (167307069/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2338578209/2500000000) ≤ Real.cos (2847/1024) ∧ Real.cos (2847/1024) ≤ (-1870862567/2000000000)) ∧ ((707017153/2000000000) ≤ Real.sin (2847/1024) ∧ Real.sin (2847/1024) ≤ (1767542883/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((469638479/2500000000) ≤ Real.cos (5019/1024) ∧ Real.cos (5019/1024) ≤ (1878553917/10000000000)) ∧ ((-2455491743/2500000000) ≤ Real.sin (5019/1024) ∧ Real.sin (5019/1024) ≤ (-9821966971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-8404165167/10000000000) ≤ Real.cos (5261/2048) ∧ Real.cos (5261/2048) ≤ (-4202082583/5000000000)) ∧ ((5419410287/10000000000) ≤ Real.sin (5261/2048) ∧ Real.sin (5261/2048) ≤ (338713143/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((193830713/200000000) ≤ Real.cos (255/1024) ∧ Real.cos (255/1024) ≤ (9691535651/10000000000)) ∧ ((1232288189/5000000000) ≤ Real.sin (255/1024) ∧ Real.sin (255/1024) ≤ (2464576379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-9835470391/10000000000) ≤ Real.cos (3403/1024) ∧ Real.cos (3403/1024) ≤ (-983547039/1000000000)) ∧ ((-1806522127/10000000000) ≤ Real.sin (3403/1024) ∧ Real.sin (3403/1024) ≤ (-903261063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((2253045051/2500000000) ≤ Real.cos (5975/1024) ∧ Real.cos (5975/1024) ≤ (1802436041/2000000000)) ∧ ((-4333659881/10000000000) ≤ Real.sin (5975/1024) ∧ Real.sin (5975/1024) ≤ (-108341497/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-521532849/5000000000) ≤ Real.cos (3431/2048) ∧ Real.cos (3431/2048) ≤ (-1043065697/10000000000)) ∧ ((4972725961/5000000000) ≤ Real.sin (3431/2048) ∧ Real.sin (3431/2048) ≤ (9945451923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-1862079809/2000000000) ≤ Real.cos (7199/2048) ∧ Real.cos (7199/2048) ≤ (-2327599761/2500000000)) ∧ ((-3649173829/10000000000) ≤ Real.sin (7199/2048) ∧ Real.sin (7199/2048) ≤ (-912293457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((1031499607/2500000000) ≤ Real.cos (5261/1024) ∧ Real.cos (5261/1024) ≤ (4125998429/10000000000)) ∧ ((-1138640479/1250000000) ≤ Real.sin (5261/1024) ∧ Real.sin (5261/1024) ≤ (-9109123831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((1192059161/1250000000) ≤ Real.cos (313/1024) ∧ Real.cos (313/1024) ≤ (9536473289/10000000000)) ∧ ((3009265229/10000000000) ≤ Real.sin (313/1024) ∧ Real.sin (313/1024) ≤ (300926523/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-48325469/1000000000) ≤ Real.cos (829/512) ∧ Real.cos (829/512) ≤ (-483254689/10000000000)) ∧ ((9988316419/10000000000) ≤ Real.sin (829/512) ∧ Real.sin (829/512) ≤ (499415821/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-7117446669/10000000000) ≤ Real.cos (8029/2048) ∧ Real.cos (8029/2048) ≤ (-1779361667/2500000000)) ∧ ((-878047843/1250000000) ≤ Real.sin (8029/2048) ∧ Real.sin (8029/2048) ≤ (-7024382743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((113510281/500000000) ≤ Real.cos (1265/256) ∧ Real.cos (1265/256) ≤ (2270205621/10000000000)) ∧ ((-9738899653/10000000000) ≤ Real.sin (1265/256) ∧ Real.sin (1265/256) ≤ (-2434724913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((9243057787/10000000000) ≤ Real.cos (6033/1024) ∧ Real.cos (6033/1024) ≤ (2310764447/2500000000)) ∧ ((-477065947/1250000000) ≤ Real.sin (6033/1024) ∧ Real.sin (6033/1024) ≤ (-152661103/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((4393752089/5000000000) ≤ Real.cos (1019/2048) ∧ Real.cos (1019/2048) ≤ (8787504179/10000000000)) ∧ ((4772815763/10000000000) ≤ Real.sin (1019/2048) ∧ Real.sin (1019/2048) ≤ (1193203941/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-673227907/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6688853939/10000000000) := imul_px (-673227907/1000000000) (-6688853939/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-127523479/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-615324021/5000000000) := imul_px (-127523479/1000000000) (-615324021/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (326772093/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3311146061/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-127523479/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-615324021/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4882335933/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4819060707/10000000000) := imul_px (-4882335933/10000000000) (-4819060707/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (309439951/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1269421969/5000000000) := imul_nn (309439951/1250000000) (1269421969/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1614615003/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-753957323/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (600142409/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (163524487/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2156455681/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2189003771/5000000000) := imul_nn (2156455681/5000000000) (2189003771/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1651375649/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (171601531/1000000000) := imul_nn (1651375649/10000000000) (171601531/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2698296359/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (89690403/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2851660467/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1512105603/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-394322283/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-969376211/2500000000) := imul_px (-394322283/1000000000) (-969376211/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1668207/12500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-126868807/1000000000) := imul_px (-1668207/12500000) (-126868807/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1244926471/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-251852987/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1517094867/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (27430049/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (707376559/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (900401113/2500000000) := imul_nn (707376559/2000000000) (900401113/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1106745569/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1042939689/10000000000) := imul_px (-1106745569/10000000000) (-1042939689/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (572989081/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (324274063/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (205174649/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (712583447/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-478988513/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-894933993/10000000000) := imul_px (-478988513/5000000000) (-894933993/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (652895337/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3328433337/10000000000) := imul_nn (652895337/2000000000) (3328433337/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (666989649/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1699258511/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3674825983/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (252563549/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2740582711/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-667459183/2500000000) := imul_px (-2740582711/10000000000) (-667459183/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-106849789/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-819591671/5000000000) := imul_px (-106849789/625000000) (-819591671/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1406603413/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-970578221/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1965229359/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1200916721/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (421951153/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1758871279/10000000000) := imul_nn (421951153/2500000000) (1758871279/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1234396781/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1198800501/5000000000) := imul_px (-1234396781/5000000000) (-1198800501/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (281201199/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (394146529/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-503564203/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (105811/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (121316629/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2494602239/10000000000) := imul_nn (121316629/500000000) (2494602239/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1330783639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (139850437/1000000000) := imul_nn (1330783639/10000000000) (139850437/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2707533779/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3282895297/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (206804859/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (140273681/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-708185269/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-162125143/2500000000) := imul_px (-708185269/10000000000) (-162125143/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2551590641/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (522479883/2000000000) := imul_nn (2551590641/10000000000) (522479883/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (199934851/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (105375789/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3378810077/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (160605449/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2557196803/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2502701913/10000000000) := imul_px (-2557196803/10000000000) (-2502701913/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (245981009/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (300085779/10000000000) := imul_nn (245981009/10000000000) (300085779/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-557848293/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (32923203/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1812395543/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1078805501/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-336245457/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-319621703/2500000000) := imul_px (-336245457/2500000000) (-319621703/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-417000091/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2018124183/10000000000) := imul_px (-417000091/2000000000) (-2018124183/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1902830121/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-573397/5000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1539790631/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2297097821/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (125361019/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (533367497/5000000000) := imul_nn (125361019/1250000000) (533367497/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1064145281/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-806253/3906250) := imul_px (-1064145281/5000000000) (-806253/3906250) hp14 hs14 (by norm_num)
  have hS14 : (-899941969/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-40029503/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-588499931/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (233090141/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (548983319/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2250304711/10000000000) := imul_nn (548983319/2500000000) (2250304711/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-375989837/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-322612741/10000000000) := imul_px (-375989837/10000000000) (-322612741/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1295991307/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (434049141/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-120561221/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-447613/50000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39371453002998159369/1024000000000000000) := imul_nn (7869993088074953017/204800000000000000) (39371453002998159369/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (95497/131072) (98295/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (757/1024) (1399/131072) (by norm_num) hx16
  have hc16r : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (746159979/1000000000) := cos_encl2 _ (757/1024) (isub (1463471069/2000000000) (746159979/1000000000) (imul_nn (7389267101/10000000000) (3694844017/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-17977939/2500000000) (17977939/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1704067611/2500000000) := sin_encl2 _ (757/1024) (iadd (6658138657/10000000000) (1704067611/2500000000) (imul_nn (3368506331/5000000000) (6737396439/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-15774801/2000000000) (15774801/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (746159979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1704067611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1571967249/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (819028677/5000000000) := imul_nn (1571967249/10000000000) (819028677/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1430349547/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (748193567/5000000000) := imul_nn (1430349547/10000000000) (748193567/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (716989639/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3808303059/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (465859779/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (703432267/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160929351155787961911/4096000000000000000) := imul_nn (4021038038550450463/102400000000000000) (160929351155787961911/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1667599/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3235/2048) (11279/1048576) (by norm_num) hx17
  have hc17r : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (981591/500000000) := cos_encl2 _ (3235/2048) (isub (-39098961/2000000000) (981591/500000000) (imul_py (-87934037/10000000000) (-21982237/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-1680637/156250000) (1680637/156250000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000111847/2000000000) := sin_encl2 _ (3235/2048) (iadd (9998089021/10000000000) (2000111847/2000000000) (imul_nn (9999034883/10000000000) (9999613373/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-472931/5000000000) (472931/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (981591/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2000111847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-5189719/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (2084631/5000000000) := imul_px (-5189719/1250000000) (2084631/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (259604381/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123845373/10000000000) := imul_nn (259604381/1250000000) (2123845373/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (706610201/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3812472321/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2542694827/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3530709907/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1727526521/10000000000) (-62932471/500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (8810350667/2500000000) (48961878279/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-88225223/1250000000) (35438727/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (32808074363/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (47774106313/10000000000) := iadd (32808074363/10000000000) (47774106313/10000000000) (iadd (33513876147/10000000000) (47703228859/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7834816623/2000000000) (26434599647/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1599852927/10000000000) (-113229379/1000000000) hM hI17 (by norm_num)
  have f3 := icmul (4413274477/1250000000) (36105371341/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1050251391/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3832571281/2000000000) := isub (1050251391/2500000000) (3832571281/2000000000) (isub (8061275381/2000000000) (54469052221/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1889197/10000000000) (4703183/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (14392324911/5000000000) (14726140263/5000000000) hT hi17 (by norm_num)
  have hY := iadd (46052417/16000000) (14735546629/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-143936147/2500000000) (14454239/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-192473487/2000000000) (-924840607/10000000000) hM hi17 (by norm_num)
  have hYI := isub (349096019/10000000000) (1020184391/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192557003081/1000000000) (-1923393404483/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6496810913/5000000000) (15167503357/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-200705149/2500000000) (79945339/100000000) hw hr17 (by norm_num)
  have g2 := imul_nn (67464023/250000000) (3221343183/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (473935081/2500000000) (11215877083/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12594413/2000000000) (632373/1000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-408961300033/10000000000) (-49932135419/1250000000) hw hi17 (by norm_num)
  have hZI := isub (399394111287/10000000000) (408967623763/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9040910289/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (33437705791/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5648727639/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (419861033/200000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9040910289/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5648727639/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (56801/4096) (1781511/8388608) (9040910289/5000000000) (5648727639/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6725373453/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6682109237/10000000000) := imul_px (-6725373453/10000000000) (-6682109237/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1310491733/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-31685911/250000000) := imul_px (-1310491733/10000000000) (-31685911/250000000) hp2 hs2 (by norm_num)
  have hS2 : (3274626547/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3317890763/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1310491733/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-31685911/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-980572099/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-967964319/2000000000) := imul_px (-980572099/2000000000) (-967964319/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2435319229/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (62458611/250000000) := imul_nn (2435319229/10000000000) (62458611/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-407058487/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-95120677/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (140603437/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (307727/2500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4295169237/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4360769347/10000000000) := imul_nn (4295169237/10000000000) (4360769347/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1695423989/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1760904623/10000000000) := imul_nn (1695423989/10000000000) (1760904623/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2666935289/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (567767703/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (564050297/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2991812623/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-392721127/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3861164299/10000000000) := imul_px (-392721127/1000000000) (-3861164299/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-691148399/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1316224841/10000000000) := imul_px (-691148399/5000000000) (-1316224841/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1260275981/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-127790723/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1437954687/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (837793891/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1775723757/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3615752327/10000000000) := imul_nn (1775723757/5000000000) (3615752327/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-528845523/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-994203679/10000000000) := imul_px (-528845523/5000000000) (-994203679/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2291171533/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2593426543/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (380263641/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (681384103/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-503164061/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-235738039/2500000000) := imul_px (-503164061/5000000000) (-235738039/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1625167743/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3314737099/10000000000) := imul_nn (1625167743/5000000000) (3314737099/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1284843411/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1650474387/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3630599127/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1998060601/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1357205679/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2643036781/10000000000) := imul_px (-1357205679/5000000000) (-2643036781/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1752090931/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-840405599/5000000000) := imul_px (-1752090931/10000000000) (-840405599/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1429567947/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-496281197/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (469627049/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (578827501/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (215973543/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1799191021/10000000000) := imul_nn (215973543/1250000000) (1799191021/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1219999569/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-473703867/2000000000) := imul_px (-1219999569/5000000000) (-473703867/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (298220397/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (806628627/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-280745471/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-53209331/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (480320071/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2470615167/10000000000) := imul_nn (480320071/2000000000) (2470615167/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (85829679/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (72104253/500000000) := imul_nn (85829679/625000000) (72104253/500000000) hp10 hs10 (by norm_num)
  have hS10 : (168738797/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1638621897/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (405891961/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1388875729/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-151050327/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-173625427/2500000000) := imul_px (-151050327/2000000000) (-173625427/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (158659859/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2600095579/10000000000) := imul_nn (158659859/625000000) (2600095579/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1944569117/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1291371043/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1675170833/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (997242827/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2561360593/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2507785337/10000000000) := imul_px (-2561360593/10000000000) (-2507785337/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (199954039/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (252130959/10000000000) := imul_nn (199954039/10000000000) (252130959/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-154197869/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (74956749/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (710059141/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4241102267/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-652224777/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-309598459/2500000000) := imul_px (-652224777/5000000000) (-309598459/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2110040341/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-510880551/2500000000) := imul_px (-2110040341/10000000000) (-510880551/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-192124103/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1163437087/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (360063841/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2197580063/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (208902927/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (277151479/2500000000) := imul_nn (208902927/2000000000) (277151479/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-421463797/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2042726529/10000000000) := imul_px (-421463797/2000000000) (-2042726529/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-175345279/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-54831171/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-667063621/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (77426767/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (550755979/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2256585189/10000000000) := imul_nn (550755979/2500000000) (2256585189/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-82471709/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-277395203/10000000000) := imul_px (-82471709/2500000000) (-277395203/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1326297521/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1100877009/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-996950457/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-122541669/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78742906005944232221/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (78742906005944232221/2048000000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (785979/1048576) (808389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1557/2048) (11205/1048576) (by norm_num) hx16
  have hc16r : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1830061981/2500000000) := cos_encl2 _ (1557/2048) (isub (7172559653/10000000000) (1830061981/2500000000) (imul_nn (7246196917/10000000000) (362330533/500000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-4602329/625000000) (4602329/625000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (348424567/500000000) := sin_encl2 _ (1557/2048) (iadd (1703306121/2500000000) (348424567/500000000) (imul_nn (6890661191/10000000000) (6891054633/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-77436707/10000000000) (77436707/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1830061981/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (348424567/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (154086119/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (321405229/2000000000) := imul_nn (154086119/1000000000) (321405229/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (45739569/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1529804439/10000000000) := imul_nn (45739569/312500000) (1529804439/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2867158711/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3808780163/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (466715751/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (140726277/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40232337788920933019/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (40232337788920933019/1024000000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1667525/1048576) (1690171/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3279/2048) (11323/1048576) (by norm_num) hx17
  have hc17r : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-97389979/5000000000) := cos_encl2 _ (3279/2048) (isub (-41066771/1000000000) (-97389979/5000000000) (imul_py (-15136633/500000000) (-2364961/78125000) pt63.1 hd17.1 (by norm_num)) (imul_px (-2158701/200000000) (2158701/200000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999342821/5000000000) := sin_encl2 _ (3279/2048) (iadd (1998312957/2000000000) (4999342821/5000000000) (imul_nn (999483383/1000000000) (9995416597/10000000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-653809/2000000000) (653809/2000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-97389979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4999342821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-17442919/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-10115079/2500000000) := imul_px (-17442919/2000000000) (-10115079/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2075479813/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123447473/10000000000) := imul_nn (2075479813/10000000000) (2123447473/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (694986029/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3768319847/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (635548891/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3530710243/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1707519931/10000000000) (-154742983/1250000000) hM hS17 (by norm_num)
  have e2 := imul_nn (22033577/6250000) (24494302311/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (-296529623/2000000000) (-171956343/2500000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (16031777577/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (23531417693/5000000000) := iadd (16031777577/5000000000) (23531417693/5000000000) (iadd (33546203269/10000000000) (23875330379/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38550684993/10000000000) (26142718939/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1599853079/10000000000) (-566035731/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (35283156821/10000000000) (36098607041/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1792074707/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2325266767/1250000000) := isub (1792074707/5000000000) (2325266767/1250000000) (isub (7936551291/2000000000) (53885290957/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4504371/2500000000) (19759557/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (7195393607/2500000000) (3682854211/1250000000) hT hi17 (by norm_num)
  have hY := iadd (3599948989/1250000000) (14751176401/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-605051253/5000000000) (-280540333/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-962187137/10000000000) (-57764819/625000000) hM hi17 (by norm_num)
  have hYI := isub (-142932701/5000000000) (401106471/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385533935547/2000000000) (-120343244113/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (13000717163/10000000000) (777/512) hT h2s (by norm_num)
  have g1 := imul_nx (973825137/1250000000) (525377907/312500000) hw hr17 (by norm_num)
  have g2 := imul_nn (1349136301/5000000000) (644499487/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (5244436849/5000000000) (20034590459/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-66177481/5000000000) (-1643791/312500000) hwi hr17 (by norm_num)
  have g4 := imul_py (-409330530597/10000000000) (-399631958059/10000000000) hw hi17 (by norm_num)
  have hZI := isub (399499603097/10000000000) (81855585857/2000000000) g3 g4 (by norm_num)
  have hPR2 : (43409487/25000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (32761248207/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1068385513/2000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (20751331197/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (43409487/25000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1068385513/2000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (111/8) (1781511/8388608) (43409487/25000000) (1068385513/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6695921097/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3326364959/5000000000) := imul_px (-6695921097/10000000000) (-3326364959/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-317086957/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-153000221/1250000000) := imul_px (-317086957/2500000000) (-153000221/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3304078903/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1673635041/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-317086957/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-153000221/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-484061063/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-597234521/1250000000) := imul_px (-484061063/1000000000) (-597234521/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2454363383/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (251714653/1000000000) := imul_nn (2454363383/10000000000) (251714653/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1536531727/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-715303043/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (237203111/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (646572381/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp68 rp69 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1066613127/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4330848131/10000000000) := imul_nn (1066613127/2500000000) (4330848131/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (408396741/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (212191323/1250000000) := imul_nn (408396741/2500000000) (212191323/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2729920781/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (580048409/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2819602519/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1495337673/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-486744067/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3829054939/10000000000) := imul_px (-486744067/1250000000) (-3829054939/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-164736287/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-626417827/5000000000) := imul_px (-164736287/1250000000) (-626417827/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-232806351/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-464406447/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1501712223/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (434459923/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (697543623/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3551540053/10000000000) := imul_nn (697543623/2000000000) (3551540053/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1091361161/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-205688447/2000000000) := imul_px (-1091361161/10000000000) (-205688447/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (58092159/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2622727159/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (205175531/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (709397457/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-47176179/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-176286351/2000000000) := imul_px (-47176179/500000000) (-176286351/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (160761209/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3278215713/10000000000) := imul_nn (160761209/500000000) (3278215713/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (69008139/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (435323851/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1812787621/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (398761317/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp76 rp77 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2696420141/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2626814031/10000000000) := imul_px (-2696420141/10000000000) (-2626814031/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-210255959/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1612768957/10000000000) := imul_px (-210255959/1250000000) (-1612768957/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1316257361/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-885518627/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (194352757/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2374844213/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp78 rp79 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1659079167/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (69157459/400000000) := imul_nn (1659079167/10000000000) (69157459/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-1213388179/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1178397619/5000000000) := imul_px (-1213388179/5000000000) (-1178397619/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (171410903/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (105427231/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-120812197/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (721959/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (595768851/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2450128381/10000000000) := imul_nn (595768851/2500000000) (2450128381/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (40845567/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (171696473/1250000000) := imul_nn (40845567/312500000) (171696473/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (272589721/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3293546229/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (205952339/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1391620759/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-139008387/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-12729301/200000000) := imul_px (-139008387/2000000000) (-12729301/200000000) hp11 hc11 (by norm_num)
  have hi11 : (2504235669/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1281957719/5000000000) := imul_nn (2504235669/10000000000) (1281957719/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (81234211/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2657081179/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (133121801/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3955536197/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-501606377/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1227292509/5000000000) := imul_px (-501606377/2000000000) (-1227292509/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (241251783/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (294316301/10000000000) := imul_nn (241251783/10000000000) (294316301/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-47717661/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (202496161/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (446162101/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2124926249/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-329574627/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-50124907/400000000) := imul_px (-329574627/2500000000) (-50124907/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-1021817891/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1978086243/10000000000) := imul_px (-1021817891/5000000000) (-1978086243/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-897737559/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-525313257/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (762830513/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (454353251/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (982422629/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (522483427/5000000000) := imul_nn (982422629/10000000000) (522483427/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1042429987/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-202188833/1000000000) := imul_px (-1042429987/5000000000) (-202188833/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-813052489/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-282983/500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-139799737/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (9995117/400000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp90 rp91 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (429992529/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (88127839/400000000) := imul_nn (429992529/2000000000) (88127839/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-184059361/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-12634361/400000000) := imul_px (-184059361/5000000000) (-12634361/400000000) hp15 hs15 (by norm_num)
  have hS15 : (334227539/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (439507263/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-92731767/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-659811/100000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp92 rp93 h1 h2
  have hx16r : (7869993088074953017/204800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39371453002998159369/1024000000000000000) := imul_nn (7869993088074953017/204800000000000000) (39371453002998159369/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (95497/131072) (98295/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (757/1024) (1399/131072) (by norm_num) hx16
  have hc16r : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (746159979/1000000000) := cos_encl2 _ (757/1024) (isub (1463471069/2000000000) (746159979/1000000000) (imul_nn (7389267101/10000000000) (3694844017/5000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-17977939/2500000000) (17977939/2500000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1704067611/2500000000) := sin_encl2 _ (757/1024) (iadd (6658138657/10000000000) (1704067611/2500000000) (imul_nn (3368506331/5000000000) (6737396439/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-15774801/2000000000) (15774801/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1463471069/2000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (746159979/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6658138657/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1704067611/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (153828351/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1602957109/10000000000) := imul_nn (153828351/1000000000) (1602957109/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1399700359/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (292864519/2000000000) := imul_nn (1399700359/10000000000) (292864519/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (1437596833/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (237530839/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (472382689/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (279668299/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (4021038038550450463/102400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160929351155787961911/4096000000000000000) := imul_nn (4021038038550450463/102400000000000000) (160929351155787961911/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1645041/1048576) (1667599/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3235/2048) (11279/1048576) (by norm_num) hx17
  have hc17r : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (981591/500000000) := cos_encl2 _ (3235/2048) (isub (-39098961/2000000000) (981591/500000000) (imul_py (-87934037/10000000000) (-21982237/2500000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-1680637/156250000) (1680637/156250000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000111847/2000000000) := sin_encl2 _ (3235/2048) (iadd (9998089021/10000000000) (2000111847/2000000000) (imul_nn (9999034883/10000000000) (9999613373/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-472931/5000000000) (472931/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-39098961/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (981591/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9998089021/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2000111847/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-8121773/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (4077991/10000000000) := imul_px (-8121773/2000000000) (4077991/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1015685379/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (41547023/200000000) := imul_nn (1015685379/5000000000) (41547023/200000000) hp17 hs17 (by norm_num)
  have hS17 : (2834584801/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (760914283/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2503753447/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (695138529/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1694223209/10000000000) (-24802617/200000000) hM hS17 (by norm_num)
  have e2 := imul_nn (6940336093/2000000000) (48198930159/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-138070141/2000000000) (69325847/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (32317106551/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (11757031289/2500000000) := iadd (32317106551/10000000000) (11757031289/2500000000) (iadd (4125932157/1250000000) (46958799309/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (196434789/50000000) (2637981701/500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1547769381/10000000000) (-1095392133/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (17266651443/5000000000) (706299391/200000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (5067380383/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3954820103/2000000000) := isub (5067380383/10000000000) (3954820103/2000000000) (isub (40382349933/10000000000) (54307403401/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-1815981/10000000000) (4520909/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (28154520979/10000000000) (28807525067/10000000000) hT hi17 (by norm_num)
  have hY := iadd (14076352499/5000000000) (28825608703/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28157033/500000000) (28275631/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-462535217/5000000000) (-444362353/5000000000) hM hi17 (by norm_num)
  have hYI := isub (162792023/5000000000) (15337839/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-30086898217/156250000) (-1923384859561/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15159225463/10000000000) (17334289551/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-785242241/10000000000) (7819486643/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3079400731/10000000000) (1800470317/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (229415849/1000000000) (11420427277/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-70392583/10000000000) (1767227/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-400006736711/10000000000) (-390710776009/10000000000) hw hi17 (by norm_num)
  have hZI := isub (195320191713/5000000000) (400013805619/10000000000) g3 g4 (by norm_num)
  have hPR2 : (17915548073/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (4125969393/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (51931787/80000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (21572160481/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17915548073/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (51931787/80000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (56801/4096) (1742511/8388608) (17915548073/10000000000) (51931787/80000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp64 rp65 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3344526387/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3323010821/5000000000) := imul_px (-3344526387/5000000000) (-3323010821/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-325853591/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-630295743/5000000000) := imul_px (-325853591/2500000000) (-630295743/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1655473613/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1676989179/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-325853591/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-630295743/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt49.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt49.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt49.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt49.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-972191957/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-479845963/1000000000) := imul_px (-972191957/2000000000) (-479845963/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (603626641/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (619248287/2500000000) := imul_nn (603626641/2500000000) (619248287/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1550012559/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-180560159/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (5555461/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (608200831/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp68 rp69 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt50.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt50.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt50.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt50.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2124450751/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4313795623/10000000000) := imul_nn (2124450751/5000000000) (4313795623/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (838580407/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (870968177/5000000000) := imul_nn (838580407/5000000000) (870968177/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2698888943/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2869314351/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1394126507/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (92448063/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp70 rp71 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt51.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt51.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt51.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt51.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-48476763/125000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3812918571/10000000000) := imul_px (-48476763/125000000) (-3812918571/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1365025097/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-81236153/625000000) := imul_px (-1365025097/10000000000) (-81236153/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1179252097/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-47180211/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1423227917/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (103659973/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt52.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt52.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt52.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt52.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (28016643/80000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (55710801/156250000) := imul_nn (28016643/80000000) (55710801/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-260747131/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-980383683/10000000000) := imul_px (-260747131/2500000000) (-980383683/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1161414139/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (655471761/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (380239393/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (135635177/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt53.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt53.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt53.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt53.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-991145181/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-116090681/1250000000) := imul_px (-991145181/10000000000) (-116090681/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (640259267/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3264726117/10000000000) := imul_nn (640259267/2000000000) (3264726117/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1331683097/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (423290399/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (223845983/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1971451001/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp76 rp77 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2670670521/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-325055743/1250000000) := imul_px (-2670670521/10000000000) (-325055743/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1723857213/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1653726007/10000000000) := imul_px (-1723857213/10000000000) (-1653726007/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-41843357/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-226821087/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (371535703/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (457835199/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp78 rp79 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt55.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt55.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt55.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt55.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1061489/6250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (884285001/5000000000) := imul_nn (1061489/6250000) (884285001/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-599617999/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-93128341/400000000) := imul_px (-599617999/2500000000) (-93128341/400000000) hp9 hs9 (by norm_num)
  have hS9 : (11231093/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (430642827/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-540793481/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-3903253/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp80 rp81 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt56.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt56.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt56.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt56.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2358784111/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2426568951/10000000000) := imul_nn (2358784111/10000000000) (2426568951/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (674395913/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (354093879/2500000000) := imul_nn (674395913/5000000000) (354093879/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2718179087/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (657570921/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (161599669/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (688671493/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt57.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt57.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt57.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt57.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-185308697/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-681612451/10000000000) := imul_px (-185308697/2500000000) (-681612451/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2491444649/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (51036799/200000000) := imul_nn (2491444649/10000000000) (51036799/200000000) hp11 hs11 (by norm_num)
  have hS11 : (1976944299/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1303121077/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1649721497/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (491147867/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp84 rp85 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt58.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt58.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt58.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt58.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2512115623/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-614892677/2500000000) := imul_px (-2512115623/10000000000) (-614892677/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (196109727/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (49456693/2000000000) := imul_nn (196109727/10000000000) (49456693/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-133792831/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (73335723/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3495552721/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4176466401/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt59.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt59.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt59.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt59.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1278570361/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1213825111/10000000000) := imul_px (-1278570361/10000000000) (-1213825111/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1034089449/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2002980387/10000000000) := imul_px (-1034089449/5000000000) (-2002980387/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-362748337/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-213430733/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1427373823/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1086743007/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp88 rp89 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt60.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt60.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt60.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt60.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1023199657/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (67873959/625000000) := imul_nn (1023199657/10000000000) (67873959/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-41286327/200000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-400208291/2000000000) := imul_px (-41286327/200000000) (-400208291/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-197635507/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (18829679/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-636942527/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (172444559/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp90 rp91 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt61.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt61.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt61.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt61.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1078452423/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (88373799/400000000) := imul_nn (1078452423/5000000000) (88373799/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-322980859/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-27158809/1000000000) := imul_px (-322980859/10000000000) (-27158809/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (683181409/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1114087327/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-479961693/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-99143531/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp92 rp93 h1 h2
  have hx16r : (78742906005944232221/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (76939337042178759/2000000000000000) := imul_nn (78742906005944232221/2048000000000000000) (76939337042178759/2000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (785979/1048576) (808389/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1557/2048) (11205/1048576) (by norm_num) hx16
  have hc16r : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1830061981/2500000000) := cos_encl2 _ (1557/2048) (isub (7172559653/10000000000) (1830061981/2500000000) (imul_nn (7246196917/10000000000) (362330533/500000000) pt62.1 hd16.1 (by norm_num)) (imul_px (-4602329/625000000) (4602329/625000000) pt62.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (348424567/500000000) := sin_encl2 _ (1557/2048) (iadd (1703306121/2500000000) (348424567/500000000) (imul_nn (6890661191/10000000000) (6891054633/10000000000) pt62.2 hd16.1 (by norm_num)) (imul_px (-77436707/10000000000) (77436707/10000000000) pt62.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7172559653/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1830061981/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1703306121/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (348424567/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (301568797/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (393147709/2500000000) := imul_nn (301568797/2000000000) (393147709/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (716151559/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (299404767/2000000000) := imul_nn (716151559/5000000000) (299404767/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2874206803/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (380076549/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (118094933/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (87367519/625000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (40232337788920933019/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (314486681190339321/8000000000000000) := imul_nn (40232337788920933019/1024000000000000000) (314486681190339321/8000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1667525/1048576) (1690171/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3279/2048) (11323/1048576) (by norm_num) hx17
  have hc17r : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-97389979/5000000000) := cos_encl2 _ (3279/2048) (isub (-41066771/1000000000) (-97389979/5000000000) (imul_py (-15136633/500000000) (-2364961/78125000) pt63.1 hd17.1 (by norm_num)) (imul_px (-2158701/200000000) (2158701/200000000) pt63.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999342821/5000000000) := sin_encl2 _ (3279/2048) (iadd (1998312957/2000000000) (4999342821/5000000000) (imul_nn (999483383/1000000000) (9995416597/10000000000) pt63.2 hd17.1 (by norm_num)) (imul_nx (-653809/2000000000) (653809/2000000000) pt63.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-41066771/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-97389979/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1998312957/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4999342821/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-42652667/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-39574593/10000000000) := imul_px (-42652667/5000000000) (-39574593/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2030045191/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2076961961/10000000000) := imul_nn (2030045191/10000000000) (2076961961/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2788901469/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3761190897/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2502424923/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (694968453/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-837452661/5000000000) (-152518049/1250000000) hM hS17 (by norm_num)
  have e2 := imul_nn (6940441311/2000000000) (48213436427/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (-725095339/5000000000) (-672768081/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (6315422111/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (23160261977/5000000000) := iadd (6315422111/2000000000) (23160261977/5000000000) (iadd (33027301233/10000000000) (9398658407/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38674900473/10000000000) (3261657731/625000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1547390697/10000000000) (-1094810903/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (34510768247/10000000000) (35308353337/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4461358039/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (9611573073/5000000000) := isub (4461358039/10000000000) (9611573073/5000000000) (isub (2485606961/625000000) (53733914393/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (4328471/2500000000) (9496883/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (28151512913/10000000000) (28817847209/10000000000) hT hi17 (by norm_num)
  have hY := iadd (28168826797/10000000000) (28855834741/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-118361151/1000000000) (-548797963/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-231224281/2500000000) (-888144771/10000000000) hM hi17 (by norm_num)
  have hYI := isub (-295466739/10000000000) (376099161/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927661132813/10000000000) (-962741680443/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3791875839/2500000000) (111/64) hT h2s (by norm_num)
  have g1 := imul_nx (7620022033/10000000000) (8221988839/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (769767931/2500000000) (1801115451/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (10699093757/10000000000) (1002310429/500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-147951439/10000000000) (-60024777/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-25022992791/625000000) (-390881823711/10000000000) hw hi17 (by norm_num)
  have hZI := isub (24420867017/625000000) (400307859879/10000000000) g3 g4 (by norm_num)
  have hPR2 : (8600819861/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (6466875257/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (386791911/625000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (21333172947/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8600819861/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (386791911/625000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (111/8) (1742511/8388608) (8600819861/5000000000) (386791911/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt96.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt96.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt96.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt96.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3365831547/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1662701849/2500000000) := imul_px (-3365831547/5000000000) (-1662701849/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-805219187/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-36220483/500000000) := imul_px (-805219187/10000000000) (-36220483/500000000) hp2 hs2 (by norm_num)
  have hS2 : (1634168453/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (837298151/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-805219187/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-36220483/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt99.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt99.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt99.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt99.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-56327973/125000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4379858493/10000000000) := imul_px (-56327973/125000000) (-4379858493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (90872979/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3033749299/10000000000) := imul_nn (90872979/312500000) (3033749299/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-618950467/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1030665889/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2102716141/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2309339639/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt102.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (871921311/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4477345313/10000000000) := imul_nn (871921311/2000000000) (4477345313/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (483888457/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1083919159/10000000000) := imul_nn (483888457/5000000000) (1083919159/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3121705621/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (26927183/78125000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (614098611/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1696629399/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt105.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt105.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt105.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt105.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-400208893/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1943588337/5000000000) := imul_px (-400208893/1000000000) (-1943588337/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-682512293/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-284738557/5000000000) := imul_px (-682512293/10000000000) (-284738557/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-880383309/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1761989/40000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1193990381/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (705945421/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt108.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt108.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt108.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt108.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (626578851/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1633875041/5000000000) := imul_nn (626578851/2000000000) (1633875041/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1715393327/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-197722143/1250000000) := imul_px (-1715393327/10000000000) (-197722143/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1126255473/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (88351651/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (134517487/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (62100227/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt111.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt111.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt111.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt111.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-60216907/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-195731029/10000000000) := imul_px (-60216907/2000000000) (-195731029/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3233428867/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1670551529/5000000000) := imul_nn (3233428867/10000000000) (1670551529/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1951426411/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2631521803/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1953008151/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2291553799/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp115 rp116 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt114.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt114.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt114.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt114.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-147073653/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1407637867/5000000000) := imul_px (-147073653/500000000) (-1407637867/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-217363679/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-192509809/2000000000) := imul_px (-217363679/2000000000) (-192509809/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-990046649/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-183753931/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2819197907/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3620558553/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp118 rp119 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1029078191/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (577742921/5000000000) := imul_nn (1029078191/10000000000) (577742921/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1351888107/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2576074349/10000000000) := imul_px (-1351888107/5000000000) (-2576074349/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (19515771/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (971731911/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (115421693/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (261121051/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt120.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt120.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt120.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt120.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (253249171/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (530258623/2000000000) := imul_nn (253249171/1000000000) (530258623/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (26502187/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (194791083/2500000000) := imul_nn (26502187/400000000) (194791083/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (642880813/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1811512513/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (48623523/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (227956067/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt123.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt123.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt123.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt123.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-77878597/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (17030501/10000000000) := imul_px (-77878597/10000000000) (17030501/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (312362591/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2595853281/10000000000) := imul_nn (312362591/1250000000) (2595853281/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (498728931/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3640055527/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (409609637/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4419501817/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt126.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt126.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt126.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt126.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-58213663/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-88299061/400000000) := imul_px (-58213663/250000000) (-88299061/400000000) hp12 hc12 (by norm_num)
  have hi12 : (159589891/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (57355877/625000000) := imul_nn (159589891/2000000000) (57355877/625000000) hp12 hs12 (by norm_num)
  have hS12 : (33019627/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (716289501/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4074826551/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5337195849/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp130 rp131 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7232900693108306357/204800000000000000) := imul_nn (9031186687618769079/256000000000000000) (7232900693108306357/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (506163/131072) (511309/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7949/2048) (2573/131072) (by norm_num) hx13
  have hc13r : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1450516813/2000000000) := cos_encl2 _ (7949/2048) (isub (-1503733493/2000000000) (-1450516813/2000000000) (imul_py (-3693168677/5000000000) (-28847321/39062500) pt129.1 hd13.1 (by norm_num)) (imul_nx (-132330111/10000000000) (132330111/10000000000) pt129.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6594773841/10000000000) := sin_encl2 _ (7949/2048) (iadd (-6886066681/10000000000) (-6594773841/10000000000) (imul_py (-3370534843/5000000000) (-1684942709/2500000000) pt129.2 hd13.1 (by norm_num)) (imul_nx (-28999399/2000000000) (28999399/2000000000) pt129.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1450516813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6594773841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-355285963/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-823121597/5000000000) := imul_px (-355285963/2000000000) (-823121597/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-101685357/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-187116093/1250000000) := imul_px (-101685357/625000000) (-187116093/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-10070823/62500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-3338503/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2447860839/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (768053421/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp133 rp134 h1 h2
  have hx14r : (116151510719650259/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9302347204730733781/256000000000000000) := imul_nn (116151510719650259/3200000000000000) (9302347204730733781/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5118477/1048576) (5160435/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5019/1024) (20979/1048576) (by norm_num) hx14
  have hc14r : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037531661/5000000000) := cos_encl2 _ (5019/1024) (isub (420417133/2500000000) (1037531661/5000000000) (imul_nn (1878177937/10000000000) (1878553917/10000000000) pt132.1 hd14.1 (by norm_num)) (imul_nx (-39301881/2000000000) (39301881/2000000000) pt132.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782416697/10000000000) := sin_encl2 _ (5019/1024) (iadd (-9859551451/10000000000) (-9782416697/10000000000) (imul_py (-2455491743/2500000000) (-1227500147/1250000000) pt132.2 hd14.1 (by norm_num)) (imul_px (-37584479/10000000000) (37584479/10000000000) pt132.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1037531661/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9782416697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (365708329/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (470256331/10000000000) := imul_nn (365708329/10000000000) (470256331/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-223439759/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2127358157/10000000000) := imul_px (-223439759/1000000000) (-2127358157/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1245623351/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (256592139/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (213463249/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (428227237/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-112259061/10000000000) (544960217/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1467976757/5000000000) (23585116907/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (2559958303/5000000000) (3291794317/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (7943611059/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (15356832879/5000000000) := iadd (7943611059/10000000000) (15356832879/5000000000) (iadd (2823694453/10000000000) (6032519281/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-17151041443/10000000000) (883257047/2500000000) hT hS14 (by norm_num)
  have f2 := imul_py (-149879533/2000000000) (-11256851/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (-1564078313/500000000) (-14891507099/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (12722027563/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (35563992113/10000000000) := isub (12722027563/10000000000) (35563992113/10000000000) (isub (-3412197327/2000000000) (4282425853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-41147429/2000000000) (-154283201/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-15382758213/5000000000) (-29259484651/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-30971253571/10000000000) (-7353441963/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5029918071/10000000000) (1618744907/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (448739611/5000000000) (488774473/5000000000) hM hi14 (by norm_num)
  have hYI := isub (32418953/80000000) (2788750203/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-474598684907/2500000000) (-473518104553/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4298095703/2500000000) (21514129639/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-17854642901/2000000000) (-34633902953/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2403555971/5000000000) (-3657435581/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-94080326447/10000000000) (-72925241487/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (314369879/5000000000) (1011715567/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (402937040883/10000000000) (42417686311/1000000000) hw hi14 (by norm_num)
  have hZI := isub (-52943515419/1250000000) (-100481331329/2500000000) g3 g4 (by norm_num)
  have hPR2 : (22090493041/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (22882606863/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3706078789/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (31145394901/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22090493041/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3706078789/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (37/64) (28199/2048) (3802097/16777216) (22090493041/10000000000) (3706078789/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt135.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt135.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-420208153/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-830243447/1250000000) := imul_px (-420208153/625000000) (-830243447/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-87677309/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-796514497/10000000000) := imul_px (-87677309/1000000000) (-796514497/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (204791847/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (419756553/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-87677309/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-796514497/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp100 rp101 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4554644949/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-553605241/1250000000) := imul_px (-4554644949/10000000000) (-553605241/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2834131347/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2959230913/10000000000) := imul_nn (2834131347/10000000000) (2959230913/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1277975397/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-8365543/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1957358257/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8448111/39062500) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (867272763/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (111390207/250000000) := imul_nn (867272763/2000000000) (111390207/250000000) hp4 hc4 (by norm_num)
  have hi4 : (132436243/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1177272879/10000000000) := imul_nn (132436243/1250000000) (1177272879/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1529194209/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (423102347/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3016848201/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (667997859/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp106 rp107 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-498334689/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3869732057/10000000000) := imul_px (-498334689/1250000000) (-3869732057/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-779833911/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-41522971/625000000) := imul_px (-779833911/10000000000) (-41522971/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-464144547/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-484913281/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (223701429/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2675621759/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp109 rp110 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt139.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt139.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1588612767/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3311105059/10000000000) := imul_nn (1588612767/5000000000) (3311105059/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-406715341/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-747059753/5000000000) := imul_px (-406715341/2500000000) (-747059753/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (56223411/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1413095889/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (305076463/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1181502253/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp112 rp113 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-39818073/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-290988667/10000000000) := imul_px (-39818073/1000000000) (-290988667/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3223536063/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (208357087/625000000) := imul_nn (3223536063/10000000000) (208357087/625000000) hp7 hs7 (by norm_num)
  have hS7 : (185075571/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2535203111/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3833688989/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (903043129/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp115 rp116 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt141.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1454316543/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2780276283/10000000000) := imul_px (-1454316543/5000000000) (-2780276283/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-11790773/100000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-32872391/312500000) := imul_px (-11790773/100000000) (-32872391/312500000) hp8 hs8 (by norm_num)
  have hS8 : (-8264667/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-61268293/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2654611689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3463299133/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp118 rp119 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt142.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt142.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (44614873/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1243217693/10000000000) := imul_nn (44614873/400000000) (1243217693/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1333428857/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2537663029/10000000000) := imul_px (-1333428857/5000000000) (-2537663029/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (57494449/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (998144521/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-489841/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (115704513/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt143.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1252382723/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2626043273/10000000000) := imul_nn (1252382723/5000000000) (2626043273/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (30012839/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (435095107/5000000000) := imul_nn (30012839/400000000) (435095107/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (512451979/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1812093897/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14761499/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (897913159/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp124 rp125 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-172993031/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-18744591/2500000000) := imul_px (-172993031/10000000000) (-18744591/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1247234153/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (518948837/2000000000) := imul_nn (1247234153/5000000000) (518948837/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (149329179/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (354920943/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (404067907/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4390570503/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp127 rp128 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2358076337/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-139944017/625000000) := imul_px (-2358076337/10000000000) (-139944017/625000000) hp12 hc12 (by norm_num)
  have hi12 : (713241387/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (207683111/2500000000) := imul_nn (713241387/10000000000) (207683111/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (31190527/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (655052579/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3945784643/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5221302947/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp130 rp131 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2677971/15625000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1584263313/10000000000) := imul_px (-2677971/15625000) (-1584263313/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1692340803/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-781366141/5000000000) := imul_px (-1692340803/10000000000) (-781366141/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1682710913/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-54831631/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1760503/7812500) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (731714133/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp133 rp134 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt147.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt147.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (225573563/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (69839603/1250000000) := imul_nn (225573563/5000000000) (69839603/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-554341769/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-105378693/500000000) := imul_px (-554341769/2500000000) (-105378693/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1231563787/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (284558669/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (9019191/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (310199361/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp149 rp150 h1 h2
  have hx15r : (76364307620854740929/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (29862600459820557/800000000000000) := imul_nn (76364307620854740929/2048000000000000000) (29862600459820557/800000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (769507/131072) (774941/131072) hx15r (by norm_num)
  have hd15 := dtrig _ (6033/1024) (2717/131072) (by norm_num) hx15
  have hc15r : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2330542709/2500000000) := cos_encl2 _ (6033/1024) (isub (1832391779/2000000000) (2330542709/2500000000) (imul_nn (9241071943/10000000000) (2310764447/2500000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-9889131/1250000000) (9889131/1250000000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3624107659/10000000000) := sin_encl2 _ (6033/1024) (iadd (-2004063761/5000000000) (-3624107659/10000000000) (imul_py (-477065947/1250000000) (-763141521/2000000000) pt148.2 hd15.1 (by norm_num)) (imul_px (-95799973/5000000000) (95799973/5000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1832391779/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2330542709/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2004063761/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3624107659/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1914521673/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (508049547/2500000000) := imul_nn (1914521673/10000000000) (508049547/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-109219591/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-757308861/10000000000) := imul_px (-109219591/1250000000) (-757308861/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (341478943/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2316756857/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-209419991/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (99210993/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp152 rp153 h1 h2
  have hx16r : (39092114689206552779/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (1956754490721357087/51200000000000000) := imul_nn (39092114689206552779/1024000000000000000) (1956754490721357087/51200000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (499499/1048576) (543957/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1019/2048) (22229/1048576) (by norm_num) hx16
  have hc16r : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8888684181/10000000000) := cos_encl2 _ (1019/2048) (isub (1085543699/1250000000) (8888684181/10000000000) (imul_nn (4392764797/5000000000) (8787504179/10000000000) pt151.1 hd16.1 (by norm_num)) (imul_px (-50590001/5000000000) (50590001/5000000000) pt151.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (991820811/2000000000) := sin_encl2 _ (1019/2048) (iadd (4585455003/10000000000) (991820811/2000000000) (imul_nn (2385871647/5000000000) (1193203941/2500000000) pt151.2 hd16.1 (by norm_num)) (imul_px (-186288291/10000000000) (186288291/10000000000) pt151.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1085543699/1250000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8888684181/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4585455003/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (991820811/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (874128293/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1868617151/10000000000) := imul_nn (874128293/5000000000) (1868617151/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (230775829/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (521262017/5000000000) := imul_nn (230775829/2500000000) (521262017/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (303901809/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (523171751/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (10677919/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (918105989/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1831101129/10000000000) (-205133721/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (294049451/2500000000) (506213517/200000000) hT hI16 (by norm_num)
  have e3 := icmul (874128293/312500000) (1868617151/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (27317202051/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (54182881661/10000000000) := iadd (27317202051/10000000000) (54182881661/10000000000) (iadd (-26196133/400000000) (4857001449/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33475496531/10000000000) (28845973693/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-803342741/10000000000) (-4504747/1250000000) hM hI16 (by norm_num)
  have f3 := icmul (230775829/156250000) (521262017/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (16831149963/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (43725637071/10000000000) := isub (16831149963/10000000000) (43725637071/10000000000) (isub (33511534507/10000000000) (58495290127/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-204380001/2500000000) (-737545747/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (6355124611/5000000000) (7185169307/5000000000) hT hi16 (by norm_num)
  have hY := iadd (5946364609/5000000000) (13632792867/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24071820053/10000000000) (25757354577/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-91220853/2000000000) (-389434211/10000000000) hM hi16 (by norm_num)
  have hYI := isub (3057656783/1250000000) (13106729421/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-237820674181/1250000000) (-1898238489627/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1721130371/1000000000) (10768890381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-35551663251/1000000000) (-20741299633/625000000) hw hr16 (by norm_num)
  have g2 := imul_nn (49649411/312500000) (2245365409/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-176963925679/5000000000) (-329615428719/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1504488753/5000000000) (4024586653/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-198347014893/10000000000) (-175227024433/10000000000) hw hi16 (by norm_num)
  have hZI := isub (178236001939/10000000000) (101185800773/5000000000) g3 g4 (by norm_num)
  have hPR2 : (18657431391/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (11629942507/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1163183263/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (16274514349/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18657431391/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1163183263/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (9/16) (37/64) (14115/1024) (1763489/8388608) (18657431391/10000000000) (1163183263/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c41
end EM

#print axioms EM.RB2_G4x_c41.tile0
#print axioms EM.RB2_G4x_c41.tile1
#print axioms EM.RB2_G4x_c41.tile2
#print axioms EM.RB2_G4x_c41.tile3
#print axioms EM.RB2_G4x_c41.tile4
#print axioms EM.RB2_G4x_c41.tile5
