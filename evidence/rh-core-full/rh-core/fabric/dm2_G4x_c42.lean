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
namespace RB2_G4x_c42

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

theorem pt0 : ((-9935342131/10000000000) ≤ Real.cos (6667/2048) ∧ Real.cos (6667/2048) ≤ (-993534213/1000000000)) ∧ ((-14191639/125000000) ≤ Real.sin (6667/2048) ∧ Real.sin (6667/2048) ≤ (-1135331119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1039130063/1250000000) ≤ Real.cos (5227/2048) ∧ Real.cos (5227/2048) ≤ (-8313040503/10000000000)) ∧ ((5558179341/10000000000) ≤ Real.sin (5227/2048) ∧ Real.sin (5227/2048) ≤ (2779089671/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1948228443/2000000000) ≤ Real.cos (467/2048) ∧ Real.cos (467/2048) ≤ (1217642777/1250000000)) ∧ ((2260563721/10000000000) ≤ Real.sin (467/2048) ∧ Real.sin (467/2048) ≤ (1130281861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((8890327551/10000000000) ≤ Real.cos (5947/1024) ∧ Real.cos (5947/1024) ≤ (17363921/19531250)) ∧ ((-4578435981/10000000000) ≤ Real.sin (5947/1024) ∧ Real.sin (5947/1024) ≤ (-228921799/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-588844327/625000000) ≤ Real.cos (3567/1024) ∧ Real.cos (3567/1024) ≤ (-9421509231/10000000000)) ∧ ((-3351889587/10000000000) ≤ Real.sin (3567/1024) ∧ Real.sin (3567/1024) ≤ (-1675944793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3821328481/10000000000) ≤ Real.cos (5227/1024) ∧ Real.cos (5227/1024) ≤ (1910664241/5000000000)) ∧ ((-9241073999/10000000000) ≤ Real.sin (5227/1024) ∧ Real.sin (5227/1024) ≤ (-4620536999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9635047287/10000000000) ≤ Real.cos (555/2048) ∧ Real.cos (555/2048) ≤ (1204380911/1250000000)) ∧ ((2676913103/10000000000) ≤ Real.sin (555/2048) ∧ Real.sin (555/2048) ≤ (167307069/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2338578209/2500000000) ≤ Real.cos (2847/1024) ∧ Real.cos (2847/1024) ≤ (-1870862567/2000000000)) ∧ ((707017153/2000000000) ≤ Real.sin (2847/1024) ∧ Real.sin (2847/1024) ≤ (1767542883/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((469638479/2500000000) ≤ Real.cos (5019/1024) ∧ Real.cos (5019/1024) ≤ (1878553917/10000000000)) ∧ ((-2455491743/2500000000) ≤ Real.sin (5019/1024) ∧ Real.sin (5019/1024) ≤ (-9821966971/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-8404165167/10000000000) ≤ Real.cos (5261/2048) ∧ Real.cos (5261/2048) ≤ (-4202082583/5000000000)) ∧ ((5419410287/10000000000) ≤ Real.sin (5261/2048) ∧ Real.sin (5261/2048) ≤ (338713143/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((193830713/200000000) ≤ Real.cos (255/1024) ∧ Real.cos (255/1024) ≤ (9691535651/10000000000)) ∧ ((1232288189/5000000000) ≤ Real.sin (255/1024) ∧ Real.sin (255/1024) ≤ (2464576379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-9835470391/10000000000) ≤ Real.cos (3403/1024) ∧ Real.cos (3403/1024) ≤ (-983547039/1000000000)) ∧ ((-1806522127/10000000000) ≤ Real.sin (3403/1024) ∧ Real.sin (3403/1024) ≤ (-903261063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((2253045051/2500000000) ≤ Real.cos (5975/1024) ∧ Real.cos (5975/1024) ≤ (1802436041/2000000000)) ∧ ((-4333659881/10000000000) ≤ Real.sin (5975/1024) ∧ Real.sin (5975/1024) ≤ (-108341497/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-521532849/5000000000) ≤ Real.cos (3431/2048) ∧ Real.cos (3431/2048) ≤ (-1043065697/10000000000)) ∧ ((4972725961/5000000000) ≤ Real.sin (3431/2048) ∧ Real.sin (3431/2048) ≤ (9945451923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-1862079809/2000000000) ≤ Real.cos (7199/2048) ∧ Real.cos (7199/2048) ≤ (-2327599761/2500000000)) ∧ ((-3649173829/10000000000) ≤ Real.sin (7199/2048) ∧ Real.sin (7199/2048) ≤ (-912293457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((1031499607/2500000000) ≤ Real.cos (5261/1024) ∧ Real.cos (5261/1024) ≤ (4125998429/10000000000)) ∧ ((-1138640479/1250000000) ≤ Real.sin (5261/1024) ∧ Real.sin (5261/1024) ≤ (-9109123831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((1192059161/1250000000) ≤ Real.cos (313/1024) ∧ Real.cos (313/1024) ≤ (9536473289/10000000000)) ∧ ((3009265229/10000000000) ≤ Real.sin (313/1024) ∧ Real.sin (313/1024) ≤ (300926523/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-48325469/1000000000) ≤ Real.cos (829/512) ∧ Real.cos (829/512) ≤ (-483254689/10000000000)) ∧ ((9988316419/10000000000) ≤ Real.sin (829/512) ∧ Real.sin (829/512) ≤ (499415821/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-7117446669/10000000000) ≤ Real.cos (8029/2048) ∧ Real.cos (8029/2048) ≤ (-1779361667/2500000000)) ∧ ((-878047843/1250000000) ≤ Real.sin (8029/2048) ∧ Real.sin (8029/2048) ≤ (-7024382743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((113510281/500000000) ≤ Real.cos (1265/256) ∧ Real.cos (1265/256) ≤ (2270205621/10000000000)) ∧ ((-9738899653/10000000000) ≤ Real.sin (1265/256) ∧ Real.sin (1265/256) ≤ (-2434724913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-2477329129/2500000000) ≤ Real.cos (3355/1024) ∧ Real.cos (3355/1024) ≤ (-1981863303/2000000000)) ∧ ((-134366893/1000000000) ≤ Real.sin (3355/1024) ∧ Real.sin (3355/1024) ≤ (-1343668929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-1698594719/2000000000) ≤ Real.cos (5295/2048) ∧ Real.cos (5295/2048) ≤ (-4246486797/5000000000)) ∧ ((1319786903/2500000000) ≤ Real.sin (5295/2048) ∧ Real.sin (5295/2048) ≤ (5279147613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((1927531373/2000000000) ≤ Real.cos (553/2048) ∧ Real.cos (553/2048) ≤ (4818828433/5000000000)) ∧ ((1333751301/5000000000) ≤ Real.sin (553/2048) ∧ Real.sin (553/2048) ≤ (2667502603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-9789437073/10000000000) ≤ Real.cos (6855/2048) ∧ Real.cos (6855/2048) ≤ (-611839817/625000000)) ∧ ((-2041303949/10000000000) ≤ Real.sin (6855/2048) ∧ Real.sin (6855/2048) ≤ (-510325987/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((9125299013/10000000000) ≤ Real.cos (12005/2048) ∧ Real.cos (12005/2048) ≤ (4562649507/5000000000)) ∧ ((-409009999/1000000000) ≤ Real.sin (12005/2048) ∧ Real.sin (12005/2048) ≤ (-4090099989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-1333947077/10000000000) ≤ Real.cos (3491/2048) ∧ Real.cos (3491/2048) ≤ (-333486769/2500000000)) ∧ ((9910629909/10000000000) ≤ Real.sin (3491/2048) ∧ Real.sin (3491/2048) ≤ (991062991/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((166138649/625000000) ≤ Real.cos (5101/1024) ∧ Real.cos (5101/1024) ≤ (531643677/2000000000)) ∧ ((-9640221731/10000000000) ≤ Real.sin (5101/1024) ∧ Real.sin (5101/1024) ≤ (-964022173/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((4695888771/5000000000) ≤ Real.cos (6075/1024) ∧ Real.cos (6075/1024) ≤ (9391777543/10000000000)) ∧ ((-3434314283/10000000000) ≤ Real.sin (6075/1024) ∧ Real.sin (6075/1024) ≤ (-1717157141/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((1935897119/10000000000) ≤ Real.cos (1409/1024) ∧ Real.cos (1409/1024) ≤ (12099357/62500000)) ∧ ((2452706443/2500000000) ≤ Real.sin (1409/1024) ∧ Real.sin (1409/1024) ≤ (9810825773/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 37 64 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((17:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3408731/16777216) :=
  rpow_hi 17 (by norm_num) (9/16) 36 64 (3408731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((9579529611/10000000000) ≤ Real.cos (149/512) ∧ Real.cos (149/512) ≤ (2394882403/2500000000)) ∧ ((1434626469/5000000000) ≤ Real.sin (149/512) ∧ Real.sin (149/512) ≤ (2869252939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((2308428139/2500000000) ≤ Real.cos (12061/2048) ∧ Real.cos (12061/2048) ≤ (9233712557/10000000000)) ∧ ((-1919541119/5000000000) ≤ Real.sin (12061/2048) ∧ Real.sin (12061/2048) ≤ (-3839082237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((-407125357/2500000000) ≤ Real.cos (111/64) ∧ Real.cos (111/64) ≤ (-1628501427/10000000000)) ∧ ((9866508151/10000000000) ≤ Real.sin (111/64) ∧ Real.sin (111/64) ≤ (1233313519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((4721362647/10000000000) ≤ Real.cos (5329/1024) ∧ Real.cos (5329/1024) ≤ (590170331/1250000000)) ∧ ((-8815255797/10000000000) ≤ Real.sin (5329/1024) ∧ Real.sin (5329/1024) ≤ (-2203813949/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((9303286669/10000000000) ≤ Real.cos (769/2048) ∧ Real.cos (769/2048) ≤ (930328667/1000000000)) ∧ ((916817087/2500000000) ≤ Real.sin (769/2048) ∧ Real.sin (769/2048) ≤ (3667268349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-9692759817/10000000000) ≤ Real.cos (5925/2048) ∧ Real.cos (5925/2048) ≤ (-1211594977/1250000000)) ∧ ((1229878769/5000000000) ≤ Real.sin (5925/2048) ∧ Real.sin (5925/2048) ≤ (2459757539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-6551205031/10000000000) ≤ Real.cos (2047/512) ∧ Real.cos (2047/512) ≤ (-655120503/1000000000)) ∧ ((-151104881/200000000) ≤ Real.sin (2047/512) ∧ Real.sin (2047/512) ≤ (-7555244049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((4762349949/5000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (9524699899/10000000000)) ∧ ((-761581079/2500000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-609264863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 38 64 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 37 64 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 38 64 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 37 64 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6659149843/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6579164971/10000000000) := imul_px (-6659149843/10000000000) (-6579164971/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-49784087/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-716606327/10000000000) := imul_px (-49784087/625000000) (-716606327/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3340850157/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3420835029/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-49784087/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-716606327/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4429544341/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1076329141/2500000000) := imul_px (-4429544341/10000000000) (-1076329141/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (571688887/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2982116683/10000000000) := imul_nn (571688887/2000000000) (2982116683/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-136086773/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-176896307/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2061899043/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (566377589/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4266189141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1095351267/2500000000) := imul_nn (4266189141/10000000000) (1095351267/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (473519721/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (530346507/5000000000) := imul_nn (473519721/5000000000) (530346507/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3177494957/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3496923533/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (601787697/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (332620337/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-975675487/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-947660623/2500000000) := imul_px (-975675487/2500000000) (-947660623/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-83195367/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-277667357/5000000000) := imul_px (-83195367/1250000000) (-277667357/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-725206991/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-293718959/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2343375549/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (173179291/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt12.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3046401831/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (158876691/500000000) := imul_nn (3046401831/10000000000) (158876691/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-834017317/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1538107703/10000000000) := imul_px (-834017317/5000000000) (-1538107703/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (58029871/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2883814861/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (135068183/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1232760953/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-292067873/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-189869421/10000000000) := imul_px (-292067873/10000000000) (-189869421/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1568298261/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (810261531/2500000000) := imul_nn (1568298261/5000000000) (810261531/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2029126967/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (16837159/62500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3811937437/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4473807077/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2847436517/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-136263691/500000000) := imul_px (-2847436517/10000000000) (-136263691/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1052073679/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-93177719/1000000000) := imul_px (-1052073679/10000000000) (-93177719/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-16366191/200000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1566419/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1379931879/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3542029887/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (994347783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (111648943/1000000000) := imul_nn (994347783/10000000000) (111648943/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-40820729/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-497826859/2000000000) := imul_px (-40820729/156250000) (-497826859/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (176038233/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (21703221/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (73668551/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (131611949/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1221498739/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (159850059/625000000) := imul_nn (1221498739/5000000000) (159850059/625000000) hp10 hc10 (by norm_num)
  have hi10 : (127828209/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (150325999/2000000000) := imul_nn (127828209/2000000000) (150325999/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2619035711/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1821380997/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (786478147/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1804525587/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-37507343/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (820211/500000000) := imul_px (-37507343/5000000000) (820211/500000000) hp11 hc11 (by norm_num)
  have hi11 : (940237/3906250) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (312549159/1250000000) := imul_nn (940237/3906250) (312549159/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (101760841/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1829583107/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3193484867/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4304918859/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2239869503/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2123410291/10000000000) := imul_px (-2239869503/10000000000) (-2123410291/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (383780771/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (882745893/10000000000) := imul_nn (383780771/5000000000) (882745893/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (152075761/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1535755923/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3961046409/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (324229047/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7232900693108306357/204800000000000000) := imul_nn (9031186687618769079/256000000000000000) (7232900693108306357/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (506163/131072) (511309/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7949/2048) (2573/131072) (by norm_num) hx13
  have hc13r : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1450516813/2000000000) := cos_encl2 _ (7949/2048) (isub (-1503733493/2000000000) (-1450516813/2000000000) (imul_py (-3693168677/5000000000) (-28847321/39062500) pt33.1 hd13.1 (by norm_num)) (imul_nx (-132330111/10000000000) (132330111/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6594773841/10000000000) := sin_encl2 _ (7949/2048) (iadd (-6886066681/10000000000) (-6594773841/10000000000) (imul_py (-3370534843/5000000000) (-1684942709/2500000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-28999399/2000000000) (28999399/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1450516813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6594773841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-853321471/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1581570793/10000000000) := imul_px (-853321471/5000000000) (-1581570793/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1563050521/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1438122137/10000000000) := imul_px (-1563050521/10000000000) (-1438122137/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-70124571/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-4581487/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (149874743/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (749908523/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (116151510719650259/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9302347204730733781/256000000000000000) := imul_nn (116151510719650259/3200000000000000) (9302347204730733781/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5118477/1048576) (5160435/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5019/1024) (20979/1048576) (by norm_num) hx14
  have hc14r : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1037531661/5000000000) := cos_encl2 _ (5019/1024) (isub (420417133/2500000000) (1037531661/5000000000) (imul_nn (1878177937/10000000000) (1878553917/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-39301881/2000000000) (39301881/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9782416697/10000000000) := sin_encl2 _ (5019/1024) (iadd (-9859551451/10000000000) (-9782416697/10000000000) (imul_py (-2455491743/2500000000) (-1227500147/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37584479/10000000000) (37584479/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (420417133/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1037531661/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9859551451/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9782416697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (70186971/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (112814887/2500000000) := imul_nn (70186971/2000000000) (112814887/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1072067701/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-408283907/2000000000) := imul_px (-1072067701/5000000000) (-408283907/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-210311313/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (202722339/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (126930243/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (42703077/250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-85523487/5000000000) (221812713/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (139662933/400000000) (4703844017/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (491308797/1000000000) (789704209/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (8233614321/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (30280479183/10000000000) := iadd (8233614321/10000000000) (30280479183/10000000000) (iadd (3320526351/10000000000) (23962845511/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1809865941/1250000000) (5582585193/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-28824577/400000000) (-51565411/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-7504473907/2500000000) (-2857987349/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (887754799/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (18160547623/5000000000) := isub (887754799/625000000) (18160547623/5000000000) (isub (-7187898353/5000000000) (3151599809/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-95187561/5000000000) (-35641821/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-29522692481/10000000000) (-28077492901/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-29713067603/10000000000) (-5644012037/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (965345019/2000000000) (6213412107/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (414663343/5000000000) (904557123/10000000000) hM hi14 (by norm_num)
  have hYI := isub (980541993/2500000000) (5384085421/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-949185162783/5000000000) (-1894048004149/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4298095703/2000000000) (25816955567/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-42832886753/5000000000) (-66468746169/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5535504841/10000000000) (-877421653/2000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-91201278347/10000000000) (-35427927217/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (188543949/2500000000) (116501477/1000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (386654659589/10000000000) (101759075529/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-5078526579/125000000) (-385489644819/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1090038983/500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (44715251947/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9093688083/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (32065430041/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1090038983/500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9093688083/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (37/64) (19/32) (28199/2048) (3648505/16777216) (1090038983/500000000) (9093688083/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1662726739/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6570400589/10000000000) := imul_px (-1662726739/2500000000) (-6570400589/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-867328519/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-196983613/2500000000) := imul_px (-867328519/10000000000) (-196983613/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (837273261/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3429599411/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-867328519/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-196983613/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-447712759/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4353466337/10000000000) := imul_px (-447712759/1000000000) (-4353466337/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1392948271/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (727216639/2500000000) := imul_nn (1392948271/5000000000) (727216639/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-564017273/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-461933463/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1918568023/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (265116513/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (848688889/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (872026763/2000000000) := imul_nn (848688889/2000000000) (872026763/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1036787251/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1152046357/10000000000) := imul_nn (1036787251/10000000000) (1152046357/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3115409899/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3436266889/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1477677637/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3272978461/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1943836627/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-754726219/2000000000) := imul_px (-1943836627/5000000000) (-754726219/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-76046769/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-323934313/5000000000) := imul_px (-76046769/1000000000) (-323934313/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-154452671/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-168682103/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (68590237/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (525021967/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt43.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3089509219/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (64393837/200000000) := imul_nn (3089509219/10000000000) (64393837/200000000) hp6 hc6 (by norm_num)
  have hi6 : (-1581946867/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1452870103/10000000000) := imul_px (-1581946867/10000000000) (-1452870103/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (289655733/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (720581911/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (612940717/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (293059933/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-193128151/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-282274353/10000000000) := imul_px (-193128151/5000000000) (-282274353/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3126999979/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3233877759/10000000000) := imul_nn (3126999979/10000000000) (3233877759/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (965494781/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2600053291/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (467492587/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4406117491/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-281564641/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2691393271/10000000000) := imul_px (-281564641/1000000000) (-2691393271/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1141383141/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-127285957/1250000000) := imul_px (-1141383141/10000000000) (-127285957/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-55291053/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-4566999/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (519711511/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (677565967/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt46.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt46.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (107772909/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (150157553/1250000000) := imul_nn (107772909/1000000000) (150157553/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-644213529/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2452019321/10000000000) := imul_px (-644213529/2500000000) (-2452019321/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (96536121/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (277480111/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (21703439/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (467905257/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt47.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (483250203/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (633310847/2500000000) := imul_nn (483250203/2000000000) (633310847/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (5654733/78125000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (419719589/5000000000) := imul_nn (5654733/78125000) (419719589/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2609323257/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (455395479/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (745509263/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (443812423/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt48.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-83315689/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-72221127/10000000000) := imul_px (-83315689/5000000000) (-72221127/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (480547459/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1249662481/5000000000) := imul_nn (480547459/2000000000) (1249662481/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2442691879/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (714188541/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1574123279/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2137287327/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2268274749/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1076916787/5000000000) := imul_px (-2268274749/10000000000) (-1076916787/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (686079369/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (99887003/1250000000) := imul_nn (686079369/10000000000) (99887003/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (17441713/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1417109131/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3834325927/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2536835339/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt50.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1646570987/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-761012891/5000000000) := imul_px (-1646570987/10000000000) (-761012891/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-812928679/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-750670297/5000000000) := imul_px (-812928679/5000000000) (-750670297/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1472153857/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-104916651/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2208468569/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (893082521/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt51.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt51.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt51.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt51.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (432922191/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (268073267/5000000000) := imul_nn (432922191/10000000000) (268073267/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2127792863/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2022434461/10000000000) := imul_px (-2127792863/10000000000) (-2022434461/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-519615833/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (431229883/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (40337853/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1549895623/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-181925107/10000000000) (21921293/500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (555413631/5000000000) (4272807953/2000000000) hT hI14 (by norm_num)
  have e3 := icmul (3030455337/5000000000) (1876512869/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6989812829/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (29308517101/10000000000) := iadd (6989812829/10000000000) (29308517101/10000000000) (iadd (185780431/2000000000) (6976789/3200000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7162478011/5000000000) (2972075097/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-81732777/1250000000) (-6554901/2000000000) hM hI14 (by norm_num)
  have f3 := icmul (-14894550041/5000000000) (-14157041227/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (14021900937/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (9096778123/2500000000) := isub (14021900937/10000000000) (9096778123/2500000000) (isub (-14292181517/10000000000) (659801241/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-11309341/500000000) (-2198433/125000000) hM hr14 (by norm_num)
  have u2 := imul_px (-14664939581/5000000000) (-13923493497/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-14778032991/5000000000) (-14011430817/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23843697/40000000) (1847585041/2500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (821613999/10000000000) (179532523/2000000000) hM hi14 (by norm_num)
  have hYI := isub (1012652327/2000000000) (1313745233/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-951270489693/5000000000) (-474553518891/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (10757064819/5000000000) (5169067383/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-10200407519/1000000000) (-41088949829/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5499352343/10000000000) (-4351091717/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-107503427533/10000000000) (-692231931/80000000) g1 g2 (by norm_num)
  have g3 := imul_nn (465697207/5000000000) (1385688781/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (383901356077/10000000000) (404821311751/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-403889917337/10000000000) (-11953614603/312500000) g3 g4 (by norm_num)
  have hPR2 : (20361342291/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (10892874143/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8333431203/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (31578602703/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20361342291/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8333431203/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (37/64) (19/32) (14115/1024) (3648505/16777216) (20361342291/10000000000) (8333431203/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp53 rp54 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt52.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt52.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6714793579/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-265305209/400000000) := imul_px (-6714793579/10000000000) (-265305209/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-946111849/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-864136093/10000000000) := imul_px (-946111849/10000000000) (-864136093/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3285206421/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (134694791/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-946111849/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-864136093/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-460180379/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2238298917/5000000000) := imul_px (-460180379/1000000000) (-2238298917/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1379772319/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2883898537/10000000000) := imul_nn (1379772319/5000000000) (2883898537/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1316597369/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1109228059/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1813432789/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (504940611/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4311207261/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4431909441/10000000000) := imul_nn (4311207261/10000000000) (4431909441/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (575368241/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1270107047/10000000000) := imul_nn (575368241/5000000000) (1270107047/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (748652473/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1661340691/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2964169271/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3289869491/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp62 rp63 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt61.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-793854363/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1925198089/5000000000) := imul_px (-793854363/2000000000) (-1925198089/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-109340389/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-757010841/10000000000) := imul_px (-109340389/1250000000) (-757010841/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-974661923/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-131928699/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2089446159/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (50657173/200000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (80464547/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3351147647/10000000000) := imul_nn (80464547/250000000) (3351147647/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1538468119/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-175898999/1250000000) := imul_px (-1538468119/10000000000) (-175898999/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2243919957/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2823432851/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (13774451/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (562833329/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp68 rp69 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-99176723/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-38507507/1000000000) := imul_px (-99176723/2000000000) (-38507507/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (1605381861/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1661782483/5000000000) := imul_nn (1605381861/5000000000) (1661782483/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (874018171/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2438357781/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1880870881/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (556153953/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt70.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt70.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt70.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt70.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-89781159/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1371760341/5000000000) := imul_px (-89781159/312500000) (-1371760341/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-253529479/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1139955167/10000000000) := imul_px (-253529479/2000000000) (-1139955167/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-562480373/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-305162901/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2494094367/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3309276457/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (600214671/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (26591721/200000000) := imul_nn (600214671/5000000000) (26591721/200000000) hp9 hc9 (by norm_num)
  have hi9 : (-2626990753/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1248231287/5000000000) := imul_px (-2626990753/10000000000) (-1248231287/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (18867149/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1024423149/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-66448193/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (812813883/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp77 rp78 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1236932123/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (649232777/2500000000) := imul_nn (1236932123/5000000000) (649232777/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (839283411/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (960521063/10000000000) := imul_nn (839283411/10000000000) (960521063/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1274666421/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3621354257/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (28255481/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (886667473/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt79.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-133013547/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-82804499/5000000000) := imul_px (-133013547/5000000000) (-82804499/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2486863131/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (647550517/2500000000) := imul_nn (2486863131/10000000000) (647550517/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (570826437/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3455745259/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (798312539/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2181768507/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-238427523/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2267565341/10000000000) := imul_px (-238427523/1000000000) (-2267565341/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (78441027/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (742593521/10000000000) := imul_nn (78441027/1250000000) (742593521/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-50484741/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (594089959/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (955194593/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1021226107/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1650230471/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-760028311/5000000000) := imul_px (-1650230471/10000000000) (-760028311/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-438753591/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-25386537/156250000) := imul_px (-438753591/2500000000) (-25386537/156250000) hp13 hs13 (by norm_num)
  have hS13 : (-1751199953/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-10371147/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (258220501/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3481392167/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp89 rp90 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt88.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (267873739/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (646401093/10000000000) := imul_nn (267873739/5000000000) (646401093/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-54920551/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2084370881/10000000000) := imul_px (-54920551/250000000) (-2084370881/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-48618099/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (314524389/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-8191127/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (698510643/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt91.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (7606507/39062500) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1031436759/5000000000) := imul_nn (7606507/39062500) (1031436759/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-395529449/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-33843003/500000000) := imul_px (-395529449/5000000000) (-33843003/500000000) hp15 hs15 (by norm_num)
  have hS15 : (731813317/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2377397907/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-92211693/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (360080613/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1704841589/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1826466163/10000000000) := imul_nn (1704841589/10000000000) (1826466163/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (997434621/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1118218683/10000000000) := imul_nn (997434621/10000000000) (1118218683/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1218327453/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (420386407/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (75317691/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1838379909/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3408731/16777216) := rpow_mid 17 (by norm_num) rp98 rp99 h1 h2
  have hx17r : (1999540317567011037/51200000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80069442316398013971/2048000000000000000) := imul_nn (1999540317567011037/51200000000000000) (80069442316398013971/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1420197/1048576) (1465435/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1409/1024) (22619/1048576) (by norm_num) hx17
  have hc17r : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2147528007/10000000000) := cos_encl2 _ (1409/1024) (isub (1723815831/10000000000) (2147528007/10000000000) (imul_nn (967723359/5000000000) (12099357/62500000) pt97.1 hd17.1 (by norm_num)) (imul_px (-211630887/10000000000) (211630887/10000000000) pt97.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852585319/10000000000) := sin_encl2 _ (1409/1024) (iadd (610423979/625000000) (9852585319/10000000000) (imul_nn (980854321/1000000000) (9810825773/10000000000) pt97.2 hd17.1 (by norm_num)) (imul_px (-20879773/5000000000) (20879773/5000000000) pt97.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1723815831/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2147528007/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (610423979/625000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9852585319/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (41883911/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (436326581/10000000000) := imul_nn (41883911/1250000000) (436326581/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1898444561/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (40036217/200000000) := imul_nn (1898444561/10000000000) (40036217/200000000) hp17 hs17 (by norm_num)
  have hS17 : (1385863097/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4640190651/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (493440563/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3840190759/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-203008341/1000000000) (-292330497/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (27206693541/10000000000) (3312000459/625000000) hT hI17 (by norm_num)
  have e3 := icmul (712026487/1250000000) (7417551877/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (30872822027/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (59240237233/10000000000) := iadd (30872822027/10000000000) (59240237233/10000000000) (iadd (25176610131/10000000000) (12955671339/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19102985951/5000000000) (64031458979/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-840041729/5000000000) (-16653619/200000000) hM hI17 (by norm_num)
  have f3 := icmul (32273557537/10000000000) (680615689/200000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2503934201/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (334379849/100000000) := isub (2503934201/5000000000) (334379849/100000000) (isub (9759663213/2500000000) (65711542437/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-2386161/125000000) (-141358199/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (5233700191/2000000000) (5524724261/2000000000) hT hi17 (by norm_num)
  have hY := iadd (1039104323/400000000) (13741131553/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4618682841/10000000000) (1505252137/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-875792247/10000000000) (-800906299/10000000000) hM hi17 (by norm_num)
  have hYI := isub (270979457/500000000) (1379360159/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-953370314837/5000000000) (-1902409143447/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17230224609/10000000000) (4312286377/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-4159808099/500000000) (-63744268199/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3271062619/10000000000) (4316190829/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-79925099361/10000000000) (-5942807737/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (115467071/2000000000) (470391293/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-190846704031/5000000000) (-361161829117/10000000000) hw hi17 (by norm_num)
  have hZI := isub (45217395559/1250000000) (47829273831/1250000000) g3 g4 (by norm_num)
  have hPR2 : (16739900771/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (11490029773/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1666349601/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (509435127/156250000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16739900771/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1666349601/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (9/16) (37/64) (28261/2048) (3408731/16777216) (16739900771/10000000000) (1666349601/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp101 rp102 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt100.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt100.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt100.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt100.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3352477957/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3329110253/5000000000) := imul_px (-3352477957/5000000000) (-3329110253/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-254407031/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-470484627/5000000000) := imul_px (-254407031/2500000000) (-470484627/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1647522043/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1670889747/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-254407031/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-470484627/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp104 rp105 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt103.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt103.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt103.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt103.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-580962319/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4562104769/10000000000) := imul_px (-580962319/1250000000) (-4562104769/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2707337517/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (280776873/1000000000) := imul_nn (2707337517/10000000000) (280776873/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-676327233/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-48813011/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1689709393/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (466699869/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp107 rp108 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt106.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (216540039/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (176250319/400000000) := imul_nn (216540039/500000000) (176250319/400000000) hp4 hc4 (by norm_num)
  have hi4 : (1254999353/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2724753/20000000) := imul_nn (1254999353/10000000000) (2724753/20000000) hp4 hs4 (by norm_num)
  have hS4 : (1489073157/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (31859327/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1472354373/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (403646997/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp110 rp111 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt109.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt109.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt109.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt109.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1974544263/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1938459403/5000000000) := imul_px (-1974544263/5000000000) (-1938459403/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-194130317/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-172448747/2000000000) := imul_px (-194130317/2000000000) (-172448747/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-242735553/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-345493053/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1974057161/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2366932241/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt112.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt112.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt112.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt112.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1652121849/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3389428143/10000000000) := imul_nn (1652121849/5000000000) (3389428143/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-723651043/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-267248389/2000000000) := imul_px (-723651043/5000000000) (-267248389/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1166650743/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2698442037/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (21070203/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (128836287/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp116 rp117 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt115.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-297099191/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-97664221/2000000000) := imul_px (-297099191/5000000000) (-97664221/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3243966761/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1655129837/5000000000) := imul_nn (3243966761/10000000000) (1655129837/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13586743/78125000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (552530233/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (942680459/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (434094997/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp119 rp120 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt118.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt118.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt118.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt118.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1417545321/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2747828727/10000000000) := imul_px (-1417545321/5000000000) (-2747828727/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-54249/400000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1245741321/10000000000) := imul_px (-54249/400000) (-1245741321/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-547993769/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-107541559/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (603624209/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3095208649/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp122 rp123 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt121.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt121.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt121.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt121.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1306393071/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1414493467/10000000000) := imul_nn (1306393071/10000000000) (1414493467/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2584218369/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2494982201/10000000000) := imul_px (-2584218369/10000000000) (-2494982201/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (210405533/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (109598209/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-169721533/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (37514153/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt124.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt124.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt124.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt124.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2484517891/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2565251837/10000000000) := imul_nn (2484517891/10000000000) (2565251837/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (942292561/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (65559527/625000000) := imul_nn (942292561/10000000000) (65559527/625000000) hp10 hs10 (by norm_num)
  have hS10 : (84216357/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3442037509/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (193142757/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1288421/7812500) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp128 rp129 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-359397117/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-130096703/5000000000) := imul_px (-359397117/10000000000) (-130096703/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (252277011/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (4131729/16000000) := imul_nn (252277011/1000000000) (4131729/16000000) hp11 hs11 (by norm_num)
  have hS11 : (2335526307/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3181844103/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1647670569/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (846301901/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp131 rp132 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt130.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt130.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt130.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt130.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2407107617/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-23377641/100000000) := imul_px (-2407107617/10000000000) (-23377641/100000000) hp12 hc12 (by norm_num)
  have hi12 : (551530417/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (326703219/5000000000) := imul_nn (551530417/10000000000) (326703219/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-7158131/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (844080003/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (769374311/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4884915943/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp134 rp135 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-791265367/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-741428593/5000000000) := imul_px (-791265367/5000000000) (-741428593/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-4537863/25000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1719847789/10000000000) := imul_px (-4537863/25000000) (-1719847789/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-413528011/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-638777183/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (406345271/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1582534077/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp137 rp138 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt136.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt136.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt136.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt136.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (315688573/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (45748681/625000000) := imul_nn (315688573/5000000000) (45748681/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-543270207/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2101035459/10000000000) := imul_px (-543270207/2500000000) (-2101035459/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-511367449/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (93201713/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-141354473/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (212806539/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp140 rp141 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt139.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt139.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (80759917/400000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2090082371/10000000000) := imul_nn (80759917/400000000) (2090082371/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-353513513/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-152001051/2500000000) := imul_px (-353513513/5000000000) (-152001051/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (996263027/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (545821021/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-848381499/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (456028491/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-955186787/10000000000) (-428081769/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11719926451/10000000000) (6299784213/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (242279751/80000000) (6270247113/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (17609855637/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (37222938009/10000000000) := iadd (17609855637/10000000000) (37222938009/10000000000) (iadd (-6337556619/5000000000) (1467925611/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13747748733/10000000000) (30160875637/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-39902493/2000000000) (185583453/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1060540539/1000000000) (-456003153/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (22496644887/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (10241448373/2500000000) := isub (22496644887/10000000000) (10241448373/2500000000) (isub (13376581827/10000000000) (15180194051/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-457205519/5000000000) (-86753817/1000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-9767191709/10000000000) (-8390042387/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-10681602747/10000000000) (-9257580557/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2786079119/1000000000) (14436672471/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (130625903/5000000000) (77331081/2500000000) hM hi15 (by norm_num)
  have hYI := isub (13775733433/5000000000) (1788255821/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910886268617/10000000000) (-381325664997/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17249145507/10000000000) (4856643677/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-399390970303/10000000000) (-384947863189/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-274702267/2000000000) (-524377649/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-200382240819/5000000000) (-385996618487/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1741299449/5000000000) (4060314133/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (23184760741/2000000000) (135104823553/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-26324444931/2000000000) (-27965872393/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5003044143/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (1616772549/400000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7459363737/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (26568596229/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5003044143/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7459363737/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (73/128) (7073/512) (1828685/8388608) (5003044143/2500000000) (7459363737/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp142 rp143 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt100.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt100.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt100.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt100.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6668745453/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6622262229/10000000000) := imul_px (-6668745453/10000000000) (-6622262229/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1012132371/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-935887471/10000000000) := imul_px (-1012132371/10000000000) (-935887471/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3331254547/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3377737771/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1012132371/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-935887471/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt103.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt103.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt103.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt103.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4607978419/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1130778963/2500000000) := imul_px (-4607978419/10000000000) (-1130778963/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2684199917/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1391886497/5000000000) := imul_nn (2684199917/10000000000) (1391886497/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-39897621/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1145378081/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (836033773/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1847885523/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp146 rp147 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt106.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt106.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt106.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt106.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (428414927/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (544849251/1250000000) := imul_nn (428414927/1000000000) (544849251/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (77592529/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (21057829/156250000) := imul_nn (77592529/625000000) (21057829/156250000) hp4 hs4 (by norm_num)
  have hS4 : (1503712699/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3213415927/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (291354801/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3195586579/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt109.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt109.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt109.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt109.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-974936237/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3828476777/10000000000) := imul_px (-974936237/2500000000) (-3828476777/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-958523363/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-13304219/156250000) := imul_px (-958523363/10000000000) (-13304219/156250000) hp5 hs5 (by norm_num)
  have hS5 : (-17846391/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-12301217/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1955024647/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2344116563/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp150 rp151 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt112.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt112.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt112.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt112.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1629156097/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1671156623/5000000000) := imul_nn (1629156097/5000000000) (1671156623/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1427183799/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-329416791/2500000000) := imul_px (-1427183799/10000000000) (-329416791/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (591498161/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (681813099/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (32990053/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1026449399/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt115.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-585233397/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-480953613/10000000000) := imul_px (-585233397/10000000000) (-480953613/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3195023763/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3260316037/10000000000) := imul_nn (3195023763/10000000000) (3260316037/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1780759247/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2246298783/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3722864611/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1071691359/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp154 rp155 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt118.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt118.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt118.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt118.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1394702317/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2703549079/10000000000) := imul_px (-1394702317/5000000000) (-2703549079/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1334370141/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-122566693/1000000000) := imul_px (-1334370141/10000000000) (-122566693/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1008645387/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-57156287/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (238849447/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1530549253/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt121.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt121.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt121.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt121.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1284159157/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (139041979/1000000000) := imul_nn (1284159157/10000000000) (139041979/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-635059201/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-490503863/2000000000) := imul_px (-635059201/2500000000) (-490503863/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (27551377/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (466584747/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-75871167/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (608579191/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt124.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt124.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt124.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt124.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2440223893/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (50390363/200000000) := imul_nn (2440223893/10000000000) (50390363/200000000) hp10 hc10 (by norm_num)
  have hi10 : (185098673/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1030251553/10000000000) := imul_nn (185098673/2000000000) (1030251553/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2715737663/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (863171911/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (773751031/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (204853843/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp160 rp161 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt127.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt127.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt127.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt127.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-176363487/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-63841103/2500000000) := imul_px (-176363487/5000000000) (-63841103/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (618987347/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2534404491/10000000000) := imul_nn (618987347/2500000000) (2534404491/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2363010689/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (99916351/312500000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3249700419/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (834647047/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp162 rp163 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt130.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt130.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt130.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt130.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2360828239/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2292818031/10000000000) := imul_px (-2360828239/10000000000) (-2292818031/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (540926643/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (640843957/10000000000) := imul_nn (540926643/10000000000) (640843957/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (43649/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (904505201/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1895313531/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (601759899/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp164 rp165 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt133.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt133.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt133.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt133.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-31022687/200000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-726719263/5000000000) := imul_px (-31022687/200000000) (-726719263/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-222391737/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1685727431/10000000000) := imul_px (-222391737/1250000000) (-1685727431/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-15489519/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-21957333/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1005746583/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3128351761/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt136.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt136.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt136.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt136.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (154623241/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (717041671/10000000000) := imul_nn (154623241/2500000000) (717041671/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-532183891/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-205816073/1000000000) := imul_px (-532183891/2500000000) (-205816073/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-116307367/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (84054173/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-58621199/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1070191031/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp168 rp169 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt139.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt139.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt139.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt139.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (988365679/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2046327663/10000000000) := imul_nn (988365679/5000000000) (2046327663/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-69222581/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-37204749/625000000) := imul_px (-69222581/1000000000) (-37204749/625000000) hp15 hs15 (by norm_num)
  have hS15 : (523136211/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2214436009/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-50591763/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (474915047/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-951515473/10000000000) (-220698089/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1397795077/1250000000) (820086457/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (2965097037/1000000000) (6138982989/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (17517094281/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (36814210423/10000000000) := iadd (17517094281/10000000000) (36814210423/10000000000) (iadd (-12133876089/10000000000) (3059647739/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7218922099/5000000000) (6118244489/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-10203253/500000000) (347818371/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-207667743/200000000) (-111614247/125000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23019165587/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (8235734931/2000000000) := isub (23019165587/10000000000) (8235734931/2000000000) (isub (14090025827/10000000000) (6159057501/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-439640709/5000000000) (-833933541/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-1912544201/2000000000) (-2053600413/2500000000) hT hi15 (by norm_num)
  have hY := iadd (-10442002423/10000000000) (-9048335193/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27277541459/10000000000) (28268897579/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (50226411/2000000000) (148720389/5000000000) hM hi15 (by norm_num)
  have hYI := isub (26980100681/10000000000) (7004441381/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1910875282289/10000000000) (-1906617338657/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2425661087/1250000000) (168633461/78125000) hT h2s (by norm_num)
  have g1 := imul_py (-39102769507/1000000000) (-188443514051/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1494175157/10000000000) (-144393779/1250000000) hwi hi15 (by norm_num)
  have hZ := iadd (-392521870227/10000000000) (-189021089167/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3835904267/10000000000) (4417015247/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (56748175619/5000000000) (13227571901/1000000000) hw hi15 (by norm_num)
  have hZI := isub (-128439814743/10000000000) (-109079335991/10000000000) g3 g4 (by norm_num)
  have hPR2 : (993029241/500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (39934977311/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4148364149/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (6770657001/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (993029241/500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4148364149/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (73/128) (37/64) (7073/512) (3580805/16777216) (993029241/500000000) (4148364149/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt52.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt52.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3321231023/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1640295901/2500000000) := imul_px (-3321231023/5000000000) (-1640295901/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-935920363/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-213706907/2500000000) := imul_px (-935920363/10000000000) (-213706907/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1678768977/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (859704099/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-935920363/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-213706907/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-904696763/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2200204737/5000000000) := imul_px (-904696763/2000000000) (-2200204737/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (678144811/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (708704073/2500000000) := imul_nn (678144811/2500000000) (708704073/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1165945861/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-480796539/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1776658881/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (247498583/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (65919171/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4336942793/10000000000) := imul_nn (65919171/156250000) (4336942793/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1126078563/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1242891281/10000000000) := imul_nn (1126078563/10000000000) (1242891281/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3052881083/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (675069943/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (725684361/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (644575989/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt61.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1935349903/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3754775403/10000000000) := imul_px (-1935349903/5000000000) (-3754775403/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-853000433/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-738211227/10000000000) := imul_px (-853000433/10000000000) (-738211227/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-817818723/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-47428211/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2049737011/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1242334359/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1564861903/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3258628939/10000000000) := imul_nn (1564861903/5000000000) (3258628939/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1495993989/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-136834247/1000000000) := imul_px (-1495993989/10000000000) (-136834247/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2311905083/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2879203251/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (276871511/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (139540781/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt67.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-120258313/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-597669/16000000) := imul_px (-120258313/2500000000) (-597669/16000000) hp7 hc7 (by norm_num)
  have hi7 : (622922027/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3224033251/10000000000) := imul_nn (622922027/2000000000) (3224033251/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1830871831/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1252830063/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3668353157/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4340359499/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt70.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt70.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt70.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt70.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2781149667/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1327906357/5000000000) := imul_px (-2781149667/10000000000) (-1327906357/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1227121721/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1103511793/10000000000) := imul_px (-1227121721/10000000000) (-1103511793/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-237569459/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-37538147/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (610307859/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1618423853/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (289978999/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (642356971/5000000000) := imul_nn (289978999/2500000000) (642356971/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1269166311/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1206104671/5000000000) := imul_px (-1269166311/5000000000) (-1206104671/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (2620477/125000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (567280677/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-48550593/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (206159591/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt76.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt76.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (477288363/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (626289999/2500000000) := imul_nn (477288363/2000000000) (626289999/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (202406117/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (926577889/10000000000) := imul_nn (202406117/2500000000) (926577889/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (103843199/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (72794427/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (356261641/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1751216253/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt79.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-64061051/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-159518931/10000000000) := imul_px (-64061051/2500000000) (-159518931/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (149713237/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2494949877/10000000000) := imul_nn (149713237/625000000) (2494949877/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2339835771/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3480202419/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1553967537/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (424616613/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2293475921/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-87248431/400000000) := imul_px (-2293475921/10000000000) (-87248431/400000000) hp12 hc12 (by norm_num)
  have hi12 : (60363037/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (714313657/10000000000) := imul_nn (60363037/1000000000) (714313657/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (927197/200000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (324747911/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (927891361/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4960479787/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1585401327/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-4563567/31250000) := imul_px (-1585401327/10000000000) (-4563567/31250000) hp13 hc13 (by norm_num)
  have hi13 : (-843034397/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1560910781/10000000000) := imul_px (-843034397/5000000000) (-1560910781/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1539041477/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-40337449/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (40509933/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1699784503/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt88.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (257052477/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (620288651/10000000000) := imul_nn (257052477/5000000000) (620288651/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2108077779/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-200016881/1000000000) := imul_px (-2108077779/10000000000) (-200016881/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1024936523/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (91787771/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-82581129/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (349850049/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15r : (7644825717708888033/204800000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298953932552245399/8000000000000000) := imul_nn (7644825717708888033/204800000000000000) (298953932552245399/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6199089/1048576) (6242511/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6075/1024) (21711/1048576) (by norm_num) hx15
  have hc15r : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9462885787/10000000000) := cos_encl2 _ (6075/1024) (isub (9318656141/10000000000) (9462885787/10000000000) (imul_nn (1877952877/2000000000) (9391777543/10000000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-17777061/2500000000) (17777061/2500000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-129564771/400000000) := sin_encl2 _ (6075/1024) (iadd (-3628773133/10000000000) (-129564771/400000000) (imul_py (-3434314283/10000000000) (-219749/640000) pt91.2 hd15.1 (by norm_num)) (imul_px (-3889177/200000000) (3889177/200000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9318656141/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9462885787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3628773133/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-129564771/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (933294693/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (39548149/200000000) := imul_nn (933294693/5000000000) (39548149/200000000) hp15 hc15 (by norm_num)
  have hi15 : (-758284861/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-81102167/1250000000) := imul_px (-758284861/10000000000) (-81102167/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (841652863/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (487269261/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-84086599/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37529143/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp172 rp173 h1 h2
  have hx16r : (3913508981440125483/102400000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19589032469810936109/512000000000000000) := imul_nn (3913508981440125483/102400000000000000) (19589032469810936109/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (543557/1048576) (587963/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1105/2048) (22203/1048576) (by norm_num) hx16
  have hc16r : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8688179319/10000000000) := cos_encl2 _ (1105/2048) (isub (4234344227/5000000000) (8688179319/10000000000) (imul_nn (8577472229/10000000000) (1072424443/1250000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-4351351/400000000) (4351351/400000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1329792557/2500000000) := sin_encl2 _ (1105/2048) (iadd (4954690873/10000000000) (1329792557/2500000000) (imul_nn (5136354691/10000000000) (513750641/1000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-90831909/5000000000) (90831909/5000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4234344227/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8688179319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (4954690873/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1329792557/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (326512321/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1749030143/10000000000) := imul_nn (326512321/2000000000) (1749030143/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (477573247/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1070809973/10000000000) := imul_nn (477573247/5000000000) (1070809973/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (618553617/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (65396507/156250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (14285063/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1821392833/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1765705689/10000000000) (-1005149627/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1575263001/10000000000) (25133976003/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (326512321/125000000) (1749030143/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1620658937/625000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (6514163583/1250000000) := iadd (1620658937/625000000) (6514163583/1250000000) (iadd (-2975667/156250000) (3016103297/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8526254203/2500000000) (28877666943/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-384200051/5000000000) (-23213227/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (477573247/312500000) (1070809973/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8509241849/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (10810347521/2500000000) := isub (8509241849/5000000000) (10810347521/2500000000) (isub (17075721633/5000000000) (14630933497/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-184468023/2500000000) (-82903519/1250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (13165910901/10000000000) (14776445629/10000000000) hT hi16 (by norm_num)
  have hY := iadd (12428038809/10000000000) (14113217477/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11251761257/5000000000) (6033855087/2500000000) hT hr16 (by norm_num)
  have v2 := imul_py (-225873979/5000000000) (-388028263/10000000000) hM hi16 (by norm_num)
  have hYI := isub (22891550777/10000000000) (12293584153/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-476679053903/2500000000) (-237798091173/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (21537780761/10000000000) (12936859131/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-166745206763/5000000000) (-310576026713/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1028586789/5000000000) (692645889/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-82858309987/2500000000) (-307805443157/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (109880481/312500000) (1131347829/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-12760817121/625000000) (-181705610451/10000000000) hw hi16 (by norm_num)
  have hZI := isub (185221785843/10000000000) (52174616313/2500000000) g3 g4 (by norm_num)
  have hPR2 : (17147719461/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (44296135911/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2844798173/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (3288258587/1000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17147719461/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2844798173/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (37/64) (19/32) (28261/2048) (1688723/8388608) (17147719461/10000000000) (2844798173/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

end RB2_G4x_c42
end EM

#print axioms EM.RB2_G4x_c42.tile0
#print axioms EM.RB2_G4x_c42.tile1
#print axioms EM.RB2_G4x_c42.tile2
#print axioms EM.RB2_G4x_c42.tile3
#print axioms EM.RB2_G4x_c42.tile4
#print axioms EM.RB2_G4x_c42.tile5
