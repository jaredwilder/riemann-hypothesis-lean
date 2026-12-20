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
namespace RB2_G4x_c43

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

theorem pt0 : ((-1978862223/2000000000) ≤ Real.cos (1683/512) ∧ Real.cos (1683/512) ≤ (-4947155557/5000000000)) ∧ ((-1450037093/10000000000) ≤ Real.sin (1683/512) ∧ Real.sin (1683/512) ≤ (-362509273/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8579441313/10000000000) ≤ Real.cos (5329/2048) ∧ Real.cos (5329/2048) ≤ (-268107541/312500000)) ∧ ((642178747/1250000000) ≤ Real.sin (5329/2048) ∧ Real.sin (5329/2048) ≤ (5137429977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9579529611/10000000000) ≤ Real.cos (149/512) ∧ Real.cos (149/512) ≤ (2394882403/2500000000)) ∧ ((1434626469/5000000000) ≤ Real.sin (149/512) ∧ Real.sin (149/512) ≤ (2869252939/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9736688167/10000000000) ≤ Real.cos (6905/2048) ∧ Real.cos (6905/2048) ≤ (-4868344083/5000000000)) ∧ ((-227967181/1000000000) ≤ Real.sin (6905/2048) ∧ Real.sin (6905/2048) ≤ (-2279671809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2308428139/2500000000) ≤ Real.cos (12061/2048) ∧ Real.cos (12061/2048) ≤ (9233712557/10000000000)) ∧ ((-1919541119/5000000000) ≤ Real.sin (12061/2048) ∧ Real.sin (12061/2048) ≤ (-3839082237/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-407125357/2500000000) ≤ Real.cos (111/64) ∧ Real.cos (111/64) ≤ (-1628501427/10000000000)) ∧ ((9866508151/10000000000) ≤ Real.sin (111/64) ∧ Real.sin (111/64) ≤ (1233313519/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4532147841/5000000000) ≤ Real.cos (7327/2048) ∧ Real.cos (7327/2048) ≤ (-9064295681/10000000000)) ∧ ((-422357003/1000000000) ≤ Real.sin (7327/2048) ∧ Real.sin (7327/2048) ≤ (-4223570029/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((4721362647/10000000000) ≤ Real.cos (5329/1024) ∧ Real.cos (5329/1024) ≤ (590170331/1250000000)) ∧ ((-8815255797/10000000000) ≤ Real.sin (5329/1024) ∧ Real.sin (5329/1024) ≤ (-2203813949/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9303286669/10000000000) ≤ Real.cos (769/2048) ∧ Real.cos (769/2048) ≤ (930328667/1000000000)) ∧ ((916817087/2500000000) ≤ Real.sin (769/2048) ∧ Real.sin (769/2048) ≤ (3667268349/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1203177221/10000000000) ≤ Real.cos (433/256) ∧ Real.cos (433/256) ≤ (-60158861/500000000)) ∧ ((9927354359/10000000000) ≤ Real.sin (433/256) ∧ Real.sin (433/256) ≤ (248183859/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9692759817/10000000000) ≤ Real.cos (5925/2048) ∧ Real.cos (5925/2048) ≤ (-1211594977/1250000000)) ∧ ((1229878769/5000000000) ≤ Real.sin (5925/2048) ∧ Real.sin (5925/2048) ≤ (2459757539/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6551205031/10000000000) ≤ Real.cos (2047/512) ∧ Real.cos (2047/512) ≤ (-655120503/1000000000)) ∧ ((-151104881/200000000) ≤ Real.sin (2047/512) ∧ Real.sin (2047/512) ≤ (-7555244049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1518659241/5000000000) ≤ Real.cos (10283/2048) ∧ Real.cos (10283/2048) ≤ (3037318483/10000000000)) ∧ ((-9527575581/10000000000) ≤ Real.sin (10283/2048) ∧ Real.sin (10283/2048) ≤ (-476378779/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4762349949/5000000000) ≤ Real.cos (6117/1024) ∧ Real.cos (6117/1024) ≤ (9524699899/10000000000)) ∧ ((-761581079/2500000000) ≤ Real.sin (6117/1024) ∧ Real.sin (6117/1024) ≤ (-609264863/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 38 64 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 37 64 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8356160707/10000000000) ≤ Real.cos (1191/2048) ∧ Real.cos (1191/2048) ≤ (2089040177/2500000000)) ∧ ((1373284799/2500000000) ≤ Real.sin (1191/2048) ∧ Real.sin (1191/2048) ≤ (5493139197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 38 64 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 37 64 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((189085131/1250000000) ≤ Real.cos (1453/1024) ∧ Real.cos (1453/1024) ≤ (1512681049/10000000000)) ∧ ((247123193/250000000) ≤ Real.sin (1453/1024) ∧ Real.sin (1453/1024) ≤ (9884927721/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 38 64 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 37 64 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-594956467/1000000000) ≤ Real.cos (2261/1024) ∧ Real.cos (2261/1024) ≤ (-5949564669/10000000000)) ∧ ((2009394813/2500000000) ≤ Real.sin (2261/1024) ∧ Real.sin (2261/1024) ≤ (8037579253/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (19/32) 38 64 (3015793/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 37 64 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1228207337/1250000000) ≤ Real.cos (6051/2048) ∧ Real.cos (6051/2048) ≤ (-1965131739/2000000000)) ∧ ((232393497/1250000000) ≤ Real.sin (6051/2048) ∧ Real.sin (6051/2048) ≤ (1859147977/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (19/32) 38 64 (730129/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 37 64 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9935342131/10000000000) ≤ Real.cos (6667/2048) ∧ Real.cos (6667/2048) ≤ (-993534213/1000000000)) ∧ ((-14191639/125000000) ≤ Real.sin (6667/2048) ∧ Real.sin (6667/2048) ≤ (-1135331119/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1039130063/1250000000) ≤ Real.cos (5227/2048) ∧ Real.cos (5227/2048) ≤ (-8313040503/10000000000)) ∧ ((5558179341/10000000000) ≤ Real.sin (5227/2048) ∧ Real.sin (5227/2048) ≤ (2779089671/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1948228443/2000000000) ≤ Real.cos (467/2048) ∧ Real.cos (467/2048) ≤ (1217642777/1250000000)) ∧ ((2260563721/10000000000) ≤ Real.sin (467/2048) ∧ Real.sin (467/2048) ≤ (1130281861/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-9876639501/10000000000) ≤ Real.cos (1689/512) ∧ Real.cos (1689/512) ≤ (-19753279/20000000)) ∧ ((-1565883833/10000000000) ≤ Real.sin (1689/512) ∧ Real.sin (1689/512) ≤ (-195735479/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((8890327551/10000000000) ≤ Real.cos (5947/1024) ∧ Real.cos (5947/1024) ≤ (17363921/19531250)) ∧ ((-4578435981/10000000000) ≤ Real.sin (5947/1024) ∧ Real.sin (5947/1024) ≤ (-228921799/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-93911139/1250000000) ≤ Real.cos (3371/2048) ∧ Real.cos (3371/2048) ≤ (-751289111/10000000000)) ∧ ((9971738297/10000000000) ≤ Real.sin (3371/2048) ∧ Real.sin (3371/2048) ≤ (4985869149/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-588844327/625000000) ≤ Real.cos (3567/1024) ∧ Real.cos (3567/1024) ≤ (-9421509231/10000000000)) ∧ ((-3351889587/10000000000) ≤ Real.sin (3567/1024) ∧ Real.sin (3567/1024) ≤ (-1675944793/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((3821328481/10000000000) ≤ Real.cos (5227/1024) ∧ Real.cos (5227/1024) ≤ (1910664241/5000000000)) ∧ ((-9241073999/10000000000) ≤ Real.sin (5227/1024) ∧ Real.sin (5227/1024) ≤ (-4620536999/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((9635047287/10000000000) ≤ Real.cos (555/2048) ∧ Real.cos (555/2048) ≤ (1204380911/1250000000)) ∧ ((2676913103/10000000000) ≤ Real.sin (555/2048) ∧ Real.sin (555/2048) ≤ (167307069/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1465367/125000000) ≤ Real.cos (3241/2048) ∧ Real.cos (3241/2048) ≤ (-117229359/10000000000)) ∧ ((249982821/250000000) ≤ Real.sin (3241/2048) ∧ Real.sin (3241/2048) ≤ (9999312841/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-2338578209/2500000000) ≤ Real.cos (2847/1024) ∧ Real.cos (2847/1024) ≤ (-1870862567/2000000000)) ∧ ((707017153/2000000000) ≤ Real.sin (2847/1024) ∧ Real.sin (2847/1024) ≤ (1767542883/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-3693168677/5000000000) ≤ Real.cos (7949/2048) ∧ Real.cos (7949/2048) ≤ (-7386337353/10000000000)) ∧ ((-3370534843/5000000000) ≤ Real.sin (7949/2048) ∧ Real.sin (7949/2048) ≤ (-1348213937/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-9922573189/10000000000) ≤ Real.cos (6689/2048) ∧ Real.cos (6689/2048) ≤ (-2480643297/2500000000)) ∧ ((-124199087/1000000000) ≤ Real.sin (6689/2048) ∧ Real.sin (6689/2048) ≤ (-1241990869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-8404165167/10000000000) ≤ Real.cos (5261/2048) ∧ Real.cos (5261/2048) ≤ (-4202082583/5000000000)) ∧ ((5419410287/10000000000) ≤ Real.sin (5261/2048) ∧ Real.sin (5261/2048) ≤ (338713143/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((193830713/200000000) ≤ Real.cos (255/1024) ∧ Real.cos (255/1024) ≤ (9691535651/10000000000)) ∧ ((1232288189/5000000000) ≤ Real.sin (255/1024) ∧ Real.sin (255/1024) ≤ (2464576379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((-9835470391/10000000000) ≤ Real.cos (3403/1024) ∧ Real.cos (3403/1024) ≤ (-983547039/1000000000)) ∧ ((-1806522127/10000000000) ≤ Real.sin (3403/1024) ∧ Real.sin (3403/1024) ≤ (-903261063/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((2253045051/2500000000) ≤ Real.cos (5975/1024) ∧ Real.cos (5975/1024) ≤ (1802436041/2000000000)) ∧ ((-4333659881/10000000000) ≤ Real.sin (5975/1024) ∧ Real.sin (5975/1024) ≤ (-108341497/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-521532849/5000000000) ≤ Real.cos (3431/2048) ∧ Real.cos (3431/2048) ≤ (-1043065697/10000000000)) ∧ ((4972725961/5000000000) ≤ Real.sin (3431/2048) ∧ Real.sin (3431/2048) ≤ (9945451923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-1862079809/2000000000) ≤ Real.cos (7199/2048) ∧ Real.cos (7199/2048) ≤ (-2327599761/2500000000)) ∧ ((-3649173829/10000000000) ≤ Real.sin (7199/2048) ∧ Real.sin (7199/2048) ≤ (-912293457/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((1031499607/2500000000) ≤ Real.cos (5261/1024) ∧ Real.cos (5261/1024) ≤ (4125998429/10000000000)) ∧ ((-1138640479/1250000000) ≤ Real.sin (5261/1024) ∧ Real.sin (5261/1024) ≤ (-9109123831/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1192059161/1250000000) ≤ Real.cos (313/1024) ∧ Real.cos (313/1024) ≤ (9536473289/10000000000)) ∧ ((3009265229/10000000000) ≤ Real.sin (313/1024) ∧ Real.sin (313/1024) ≤ (300926523/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-48325469/1000000000) ≤ Real.cos (829/512) ∧ Real.cos (829/512) ≤ (-483254689/10000000000)) ∧ ((9988316419/10000000000) ≤ Real.sin (829/512) ∧ Real.sin (829/512) ≤ (499415821/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-9480581691/10000000000) ≤ Real.cos (5771/2048) ∧ Real.cos (5771/2048) ≤ (-948058169/1000000000)) ∧ ((397621263/1250000000) ≤ Real.sin (5771/2048) ∧ Real.sin (5771/2048) ≤ (636194021/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-7117446669/10000000000) ≤ Real.cos (8029/2048) ∧ Real.cos (8029/2048) ≤ (-1779361667/2500000000)) ∧ ((-878047843/1250000000) ≤ Real.sin (8029/2048) ∧ Real.sin (8029/2048) ≤ (-7024382743/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((113510281/500000000) ≤ Real.cos (1265/256) ∧ Real.cos (1265/256) ≤ (2270205621/10000000000)) ∧ ((-9738899653/10000000000) ≤ Real.sin (1265/256) ∧ Real.sin (1265/256) ≤ (-2434724913/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-2477329129/2500000000) ≤ Real.cos (3355/1024) ∧ Real.cos (3355/1024) ≤ (-1981863303/2000000000)) ∧ ((-134366893/1000000000) ≤ Real.sin (3355/1024) ∧ Real.sin (3355/1024) ≤ (-1343668929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((-1698594719/2000000000) ≤ Real.cos (5295/2048) ∧ Real.cos (5295/2048) ≤ (-4246486797/5000000000)) ∧ ((1319786903/2500000000) ≤ Real.sin (5295/2048) ∧ Real.sin (5295/2048) ≤ (5279147613/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt131 : ((1927531373/2000000000) ≤ Real.cos (553/2048) ∧ Real.cos (553/2048) ≤ (4818828433/5000000000)) ∧ ((1333751301/5000000000) ≤ Real.sin (553/2048) ∧ Real.sin (553/2048) ≤ (2667502603/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt132 : ((-9789437073/10000000000) ≤ Real.cos (6855/2048) ∧ Real.cos (6855/2048) ≤ (-611839817/625000000)) ∧ ((-2041303949/10000000000) ≤ Real.sin (6855/2048) ∧ Real.sin (6855/2048) ≤ (-510325987/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt133 : ((9125299013/10000000000) ≤ Real.cos (12005/2048) ∧ Real.cos (12005/2048) ≤ (4562649507/5000000000)) ∧ ((-409009999/1000000000) ≤ Real.sin (12005/2048) ∧ Real.sin (12005/2048) ≤ (-4090099989/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-1333947077/10000000000) ≤ Real.cos (3491/2048) ∧ Real.cos (3491/2048) ≤ (-333486769/2500000000)) ∧ ((9910629909/10000000000) ≤ Real.sin (3491/2048) ∧ Real.sin (3491/2048) ≤ (991062991/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((-9191835199/10000000000) ≤ Real.cos (7263/2048) ∧ Real.cos (7263/2048) ≤ (-4595917599/5000000000)) ∧ ((-3938294769/10000000000) ≤ Real.sin (7263/2048) ∧ Real.sin (7263/2048) ≤ (-246143423/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((9424807847/10000000000) ≤ Real.cos (349/1024) ∧ Real.cos (349/1024) ≤ (1178100981/1250000000)) ∧ ((835650833/2500000000) ≤ Real.sin (349/1024) ∧ Real.sin (349/1024) ≤ (3342603333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-421883349/5000000000) ≤ Real.cos (1695/1024) ∧ Real.cos (1695/1024) ≤ (-843766697/10000000000)) ∧ ((9964339303/10000000000) ≤ Real.sin (1695/1024) ∧ Real.sin (1695/1024) ≤ (1245542413/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-299795329/312500000) ≤ Real.cos (731/256) ∧ Real.cos (731/256) ≤ (-9593450527/10000000000)) ∧ ((1411179203/5000000000) ≤ Real.sin (731/256) ∧ Real.sin (731/256) ≤ (2822358407/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-3420629583/5000000000) ≤ Real.cos (2027/512) ∧ Real.cos (2027/512) ≤ (-1368251833/2000000000)) ∧ ((-3646819609/5000000000) ≤ Real.sin (2027/512) ∧ Real.sin (2027/512) ≤ (-7293639217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((166138649/625000000) ≤ Real.cos (5101/1024) ∧ Real.cos (5101/1024) ≤ (531643677/2000000000)) ∧ ((-9640221731/10000000000) ≤ Real.sin (5101/1024) ∧ Real.sin (5101/1024) ≤ (-964022173/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28261/2048) ≤ t) (h4 : t ≤ (7073/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28261/2048) ≤ t ∧ t ≤ (7073/512) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9794516234889147327/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2451315004053389441/256000000000000000) := imul_nn (9794516234889147327/1024000000000000000) (2451315004053389441/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1720593/524288) (1726191/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (1683/512) (2799/524288) (by norm_num) hx2
  have hc2r : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1977285769/2000000000) := cos_encl2 _ (1683/512) (isub (-9902052383/10000000000) (-1977285769/2000000000) (imul_py (-1978862223/2000000000) (-9894170113/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1935317/2500000000) (1935317/2500000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-174649247/1250000000) := sin_encl2 _ (1683/512) (iadd (-187857443/1250000000) (-174649247/1250000000) (imul_py (-1450037093/10000000000) (-1450016427/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52822451/10000000000) (52822451/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9902052383/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1977285769/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-187857443/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-174649247/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-414545647/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1637731823/2500000000) := imul_px (-414545647/625000000) (-1637731823/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-251666567/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-925806101/10000000000) := imul_px (-251666567/2500000000) (-925806101/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (210454353/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (862268177/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-251666567/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-925806101/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15523940945011558729/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7770484717755829927/512000000000000000) := imul_nn (15523940945011558729/1024000000000000000) (7770484717755829927/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2719719/1048576) (2737177/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5329/2048) (8729/1048576) (by norm_num) hx3
  have hc3r : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2134094217/2500000000) := cos_encl2 _ (5329/2048) (isub (-4311104241/5000000000) (-2134094217/2500000000) (imul_py (-8579441313/10000000000) (-8579144037/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-42767169/10000000000) (42767169/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5208850593/10000000000) := sin_encl2 _ (5329/2048) (iadd (5065831349/10000000000) (5208850593/10000000000) (imul_nn (1027450393/2000000000) (5137429977/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-8927577/1250000000) (8927577/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4311104241/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2134094217/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5065831349/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5208850593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-182743899/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4446135789/10000000000) := imul_px (-182743899/400000000) (-4446135789/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2638516833/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2759982169/10000000000) := imul_nn (2638516833/10000000000) (2759982169/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1201327827/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-997063081/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (326370113/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (458544017/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19589032469791436019/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (490263000810363847/25600000000000000) := imul_nn (19589032469791436019/1024000000000000000) (490263000810363847/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (293975/1048576) (316329/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (149/512) (11177/1048576) (by norm_num) hx4
  have hc4r : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922022721/2000000000) := cos_encl2 _ (149/512) (isub (954840141/1000000000) (1922022721/2000000000) (imul_nn (9578985403/10000000000) (2394882403/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-30583993/10000000000) (30583993/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (92855101/312500000) := sin_encl2 _ (149/512) (iadd (691744911/2500000000) (92855101/312500000) (imul_nn (2869089937/10000000000) (2869252939/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-102110293/10000000000) (102110293/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (954840141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1922022721/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (691744911/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (92855101/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3353879/8000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (862368197/2000000000) := imul_nn (3353879/8000000) (862368197/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (151859761/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1333183591/10000000000) := imul_nn (151859761/1250000000) (1333183591/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2991020923/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (207173619/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2846728653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3167359659/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45484324843273732587/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1138355435465268427/51200000000000000) := imul_nn (45484324843273732587/2048000000000000000) (1138355435465268427/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (880597/262144) (887083/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6905/2048) (3243/262144) (by norm_num) hx5
  have hc5r : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4853870567/5000000000) := cos_encl2 _ (6905/2048) (isub (-2441222533/2500000000) (-4853870567/5000000000) (imul_py (-9736688167/10000000000) (-9735943099/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-5640393/2000000000) (5640393/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2159044179/10000000000) := sin_encl2 _ (6905/2048) (iadd (-480024999/2000000000) (-2159044179/10000000000) (imul_py (-227967181/1000000000) (-569874341/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-24090637/2000000000) (24090637/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2441222533/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4853870567/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-480024999/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2159044179/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-240688609/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-933350087/2500000000) := imul_px (-240688609/625000000) (-933350087/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-11831833/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-830324601/10000000000) := imul_px (-11831833/125000000) (-830324601/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-859996821/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-104655611/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1900182013/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1168517529/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50636914359827666581/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2534622945171265597/102400000000000000) := imul_nn (50636914359827666581/2048000000000000000) (2534622945171265597/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3080453/524288) (3094779/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12061/2048) (7163/524288) (by norm_num) hx6
  have hc6r : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4643081699/5000000000) := cos_encl2 _ (12061/2048) (isub (4590199967/5000000000) (4643081699/5000000000) (imul_nn (369314031/400000000) (9233712557/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-52450841/10000000000) (52450841/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3712569831/10000000000) := sin_encl2 _ (12061/2048) (iadd (-3965236343/10000000000) (-3712569831/10000000000) (imul_py (-1919541119/5000000000) (-119960123/312500000) pt12.2 hd6.1 (by norm_num)) (imul_px (-25230821/2000000000) (25230821/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4590199967/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4643081699/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3965236343/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3712569831/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (792089313/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (411981573/1250000000) := imul_nn (792089313/2500000000) (411981573/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1407344873/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-320322307/2500000000) := imul_px (-1407344873/10000000000) (-320322307/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2308360431/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (143861507/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (24641857/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (105574583/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54993366722425804919/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3440855621068632723/128000000000000000) := imul_nn (54993366722425804919/2048000000000000000) (3440855621068632723/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1803011/1048576) (1834237/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (111/64) (15613/1048576) (by norm_num) hx7
  have hc7r : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370352847/2500000000) := cos_encl2 _ (111/64) (isub (-6935199/39062500) (-370352847/2500000000) (imul_py (-407125357/2500000000) (-203540113/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-36727379/2500000000) (36727379/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4945378039/5000000000) := sin_encl2 _ (111/64) (iadd (1230145813/1250000000) (4945378039/5000000000) (imul_nn (986541443/1000000000) (1233313519/1250000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-12123963/5000000000) (12123963/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-6935199/39062500) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-370352847/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1230145813/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4945378039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-576403759/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-14579699/312500000) := imul_px (-576403759/10000000000) (-14579699/312500000) hp7 hc7 (by norm_num)
  have hi7 : (619868309/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (642225283/2000000000) := imul_nn (619868309/2000000000) (642225283/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (27061823/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (602669943/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (718435737/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (853374449/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58767097409387421161/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14707890024307782071/512000000000000000) := imul_nn (58767097409387421161/2048000000000000000) (14707890024307782071/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3734673/1048576) (3768175/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7327/2048) (16751/1048576) (by norm_num) hx8
  have hc8r : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8995667549/10000000000) := cos_encl2 _ (7327/2048) (isub (-9131767207/10000000000) (-8995667549/10000000000) (imul_py (-4532147841/5000000000) (-4531569537/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-2698861/400000000) (2698861/400000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-407822899/1000000000) := sin_encl2 _ (7327/2048) (iadd (-218418607/500000000) (-407822899/1000000000) (imul_py (-422357003/1000000000) (-42230311/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-14480211/1000000000) (14480211/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9131767207/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8995667549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-218418607/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-407822899/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2744455059/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2617118969/10000000000) := imul_px (-2744455059/10000000000) (-2617118969/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-131286757/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-47459337/400000000) := imul_px (-131286757/1000000000) (-47459337/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-1012498387/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-206439197/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (455862223/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (154019441/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15523940945018115281/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15540969435505386103/512000000000000000) := imul_nn (15523940945018115281/512000000000000000) (15540969435505386103/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2719719/524288) (2737177/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5329/1024) (8729/524288) (by norm_num) hx9
  have hc9r : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4868130013/10000000000) := cos_encl2 _ (5329/1024) (isub (4573940907/10000000000) (4868130013/10000000000) (imul_nn (295044267/625000000) (590170331/1250000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-29353473/2000000000) (29353473/2000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8735426883/10000000000) := sin_encl2 _ (5329/1024) (iadd (-8893862927/10000000000) (-8735426883/10000000000) (imul_py (-8815255797/10000000000) (-8814034013/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-7860713/1000000000) (7860713/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4573940907/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4868130013/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8893862927/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8735426883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1240820009/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (85422239/625000000) := imul_nn (1240820009/10000000000) (85422239/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2497003761/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1184874563/5000000000) := imul_px (-2497003761/10000000000) (-1184874563/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (114160811/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1160316627/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-108846323/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (355319847/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6507335731307828171/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8143092181376598237/256000000000000000) := imul_nn (6507335731307828171/204800000000000000) (8143092181376598237/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (187665/524288) (206063/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (769/2048) (9199/524288) (by norm_num) hx10
  have hc10r : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9367631461/10000000000) := cos_encl2 _ (769/2048) (isub (4618754931/5000000000) (9367631461/10000000000) (imul_nn (9301854653/10000000000) (930328667/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-64344791/10000000000) (64344791/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3830501027/10000000000) := sin_encl2 _ (769/2048) (iadd (1751735591/5000000000) (3830501027/10000000000) (imul_nn (183335193/500000000) (3667268349/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-81616339/5000000000) (81616339/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4618754931/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9367631461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1751735591/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3830501027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2353990259/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1237300109/5000000000) := imul_nn (2353990259/10000000000) (1237300109/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (8927879/100000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (252971061/2500000000) := imul_nn (8927879/100000000) (252971061/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2582311881/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (726983369/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (337547627/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (861261969/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33883459152264141137/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16960313264509187199/512000000000000000) := imul_nn (33883459152264141137/1024000000000000000) (16960313264509187199/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (877197/524288) (896371/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (433/256) (9587/524288) (by norm_num) hx11
  have hc11r : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1021446933/10000000000) := cos_encl2 _ (433/256) (isub (-276941271/2000000000) (-1021446933/10000000000) (imul_py (-1203177221/10000000000) (-1202976067/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90764567/5000000000) (90764567/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (62183471/62500000) := sin_encl2 _ (433/256) (iadd (495184683/500000000) (62183471/62500000) (imul_nn (496284733/500000000) (248183859/250000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-22001/10000000) (22001/10000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-276941271/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1021446933/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (495184683/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (62183471/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-346180633/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-245973699/10000000000) := imul_px (-346180633/10000000000) (-245973699/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (596224847/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2487367899/10000000000) := imul_nn (596224847/2500000000) (2487367899/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (139758203/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1694471573/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1529997321/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4209891837/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70225946829632187443/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17575744733956840189/512000000000000000) := imul_nn (70225946829632187443/2048000000000000000) (17575744733956840189/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1506847/524288) (1526753/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5925/2048) (9953/524288) (by norm_num) hx12
  have hc12r : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9644317601/10000000000) := cos_encl2 _ (5925/2048) (isub (-9739455463/10000000000) (-9644317601/10000000000) (imul_py (-9692759817/10000000000) (-9691013247/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-23347823/5000000000) (23347823/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (52875267/200000000) := sin_encl2 _ (5925/2048) (iadd (455061699/2000000000) (52875267/200000000) (imul_nn (1229657153/5000000000) (2459757539/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-184005811/10000000000) (184005811/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9739455463/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9644317601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (455061699/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (52875267/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2315438793/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2205501779/10000000000) := imul_px (-2315438793/10000000000) (-2205501779/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (520326801/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (628523047/10000000000) := imul_nn (520326801/10000000000) (628523047/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-15861509/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1183441367/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3580321443/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1209603721/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72488033791193988339/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1814188680533176739/51200000000000000) := imul_nn (72488033791193988339/2048000000000000000) (1814188680533176739/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4171883/1048576) (4212629/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (2047/512) (20373/1048576) (by norm_num) hx13
  have hc13r : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6403176109/10000000000) := cos_encl2 _ (2047/512) (isub (-6697997431/10000000000) (-6403176109/10000000000) (imul_py (-6551205031/10000000000) (-6549968509/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-366981/25000000) (366981/25000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7426533301/10000000000) := sin_encl2 _ (2047/512) (iadd (-15004939/19531250) (-7426533301/10000000000) (imul_py (-151104881/200000000) (-7553818019/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-63642359/5000000000) (63642359/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6697997431/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6403176109/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-15004939/19531250) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7426533301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1520361167/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-55853617/400000000) := imul_px (-1520361167/10000000000) (-55853617/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-435959349/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-809751949/5000000000) := imul_px (-435959349/2500000000) (-809751949/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-199958589/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-106449529/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1836484047/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1609455493/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932279989902878719/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2333256561546880387/64000000000000000) := imul_nn (932279989902878719/25600000000000000) (2333256561546880387/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (327731/65536) (330381/65536) hx14r (by norm_num)
  have hd14 := dtrig _ (10283/2048) (1325/65536) (by norm_num) hx14
  have hc14r : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3229946011/10000000000) := cos_encl2 _ (10283/2048) (isub (2844070181/10000000000) (3229946011/10000000000) (imul_nn (3036697709/10000000000) (3037318483/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-24078441/1250000000) (24078441/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-946422013/1000000000) := sin_encl2 _ (10283/2048) (iadd (-9588983769/10000000000) (-946422013/1000000000) (imul_py (-9527575581/10000000000) (-4762814159/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-15352047/2500000000) (15352047/2500000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2844070181/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (3229946011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9588983769/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-946422013/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (593507781/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (702409397/10000000000) := imul_nn (593507781/10000000000) (702409397/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-130330977/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-493754367/2500000000) := imul_px (-130330977/625000000) (-493754367/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1006160931/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (489510339/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-49762317/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (621946759/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76532206733323019731/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74820465126571307/2000000000000000) := imul_nn (76532206733323019731/2048000000000000000) (74820465126571307/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6242123/1048576) (6285493/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6117/1024) (21685/1048576) (by norm_num) hx15
  have hc15r : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9587699189/10000000000) := cos_encl2 _ (6117/1024) (isub (1891932769/2000000000) (9587699189/10000000000) (imul_nn (1904532627/2000000000) (9524699899/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6299929/1000000000) (6299929/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2848698021/10000000000) := sin_encl2 _ (6117/1024) (iadd (-3243299183/10000000000) (-2848698021/10000000000) (imul_py (-761581079/2500000000) (-380709111/1250000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-196974867/10000000000) (196974867/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1891932769/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9587699189/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3243299183/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2848698021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1850424/9765625) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2003489023/10000000000) := imul_nn (1850424/9765625) (2003489023/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-677734479/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-285306669/5000000000) := imul_px (-677734479/10000000000) (-285306669/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (177734649/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1246499681/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-57909129/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (33664009/500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39178064939595956881/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4902630008102075337/128000000000000000) := imul_nn (39178064939595956881/1024000000000000000) (4902630008102075337/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (293807/524288) (315985/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1191/2048) (11089/524288) (by norm_num) hx16
  have hc16r : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4236171919/5000000000) := cos_encl2 _ (1191/2048) (isub (8238108523/10000000000) (4236171919/5000000000) (imul_nn (8354291653/10000000000) (2089040177/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-11618313/1000000000) (11618313/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2834938459/5000000000) := sin_encl2 _ (1191/2048) (iadd (1328793201/2500000000) (2834938459/5000000000) (imul_nn (219676421/400000000) (5493139197/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-176737721/10000000000) (176737721/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8238108523/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4236171919/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1328793201/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2834938459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (794055641/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (341115997/2000000000) := imul_nn (794055641/5000000000) (341115997/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (64039927/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (285352813/2500000000) := imul_nn (64039927/625000000) (285352813/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2476784527/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4198579347/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3065399/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (226836429/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20017360579086538759/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20039317982515946103/512000000000000000) := imul_nn (20017360579086538759/512000000000000000) (20039317982515946103/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (732583/524288) (755289/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1453/1024) (11353/524288) (by norm_num) hx17
  have hc17r : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (34534611/200000000) := cos_encl2 _ (1453/1024) (isub (1298276897/10000000000) (34534611/200000000) (imul_nn (756163199/5000000000) (1512681049/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-214049501/10000000000) (214049501/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1239710439/1250000000) := sin_encl2 _ (1453/1024) (iadd (9849854401/10000000000) (1239710439/1250000000) (imul_nn (617663137/625000000) (9884927721/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-32755791/10000000000) (32755791/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1298276897/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (34534611/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9849854401/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1239710439/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (30178523/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (8390959/250000000) := imul_nn (30178523/1250000000) (8390959/250000000) hp17 hc17 (by norm_num)
  have hi17 : (1831683569/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1927779077/10000000000) := imul_nn (1831683569/10000000000) (1927779077/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2718212711/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4534217707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1929776337/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3742470509/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3015793/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10210599531234615683/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1022179972180295269/25600000000000000) := imul_nn (10210599531234615683/256000000000000000) (1022179972180295269/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2292227/1048576) (2338301/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2261/1024) (23037/1048576) (by norm_num) hx18
  have hc18r : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2885772427/5000000000) := cos_encl2 _ (2261/1024) (isub (-6126148641/10000000000) (-2885772427/5000000000) (imul_py (-594956467/1000000000) (-237925153/400000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-176583971/10000000000) (176583971/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8168289971/10000000000) := sin_encl2 _ (2261/1024) (iadd (7904928777/10000000000) (8168289971/10000000000) (imul_nn (1607127899/2000000000) (8037579253/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-65355359/5000000000) (65355359/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6126148641/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-2885772427/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7904928777/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8168289971/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-115208233/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-518732803/5000000000) := imul_px (-115208233/1000000000) (-518732803/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (142095261/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (307225407/2000000000) := imul_nn (142095261/1000000000) (307225407/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1566130381/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3496752101/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3350728947/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (659824693/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (730129/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83212789990196167239/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2603252112456320941/64000000000000000) := imul_nn (83212789990196167239/2048000000000000000) (2603252112456320941/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (6005/2048) (6097/2048) hx19r (by norm_num)
  have hd19 := dtrig _ (6051/2048) (23/1024) (by norm_num) hx19
  have hc19r : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2445355499/2500000000) := cos_encl2 _ (6051/2048) (isub (-9867416903/10000000000) (-2445355499/2500000000) (imul_py (-1228207337/1250000000) (-9823180203/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-41758207/10000000000) (41758207/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2079841483/10000000000) := sin_encl2 _ (6051/2048) (iadd (327597101/2000000000) (2079841483/10000000000) (imul_nn (1858679011/10000000000) (1859147977/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-110346753/5000000000) (110346753/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9867416903/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2445355499/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (327597101/2000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (2079841483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1798558099/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1702713933/10000000000) := imul_px (-1798558099/10000000000) (-1702713933/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (142567243/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (37909777/1000000000) := imul_nn (142567243/5000000000) (37909777/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-116213859/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (224254771/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3635863433/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2828847657/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-756859853/10000000000) (24513861/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (50172429921/10000000000) (78157966711/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-34172603881/10000000000) (-32351564727/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (15242966187/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (11476114357/2500000000) := iadd (15242966187/10000000000) (11476114357/2500000000) (iadd (12353892517/2500000000) (15651204431/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-401357727/1250000000) (24783656177/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2386840211/10000000000) (-1477069519/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (2708777617/5000000000) (720285763/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-8936649927/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (10876470577/5000000000) := isub (-8936649927/10000000000) (10876470577/5000000000) (isub (-1733792297/10000000000) (6792624097/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (138345507/2000000000) (758766699/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (393466099/1000000000) (2618514187/5000000000) hT hi19 (by norm_num)
  have hY := iadd (185055541/400000000) (5995795073/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3105762069/1250000000) (-2349628831/1000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-4997871/312500000) (-28958971/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-6182565167/2500000000) (-11668178219/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955448017121/5000000000) (-190655996561/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5390357971/2500000000) (2590209961/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (162316310877/5000000000) (171842876937/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (614790779/10000000000) (981942821/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (325247412533/10000000000) (68933539339/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-145582597/312500000) (-458911881/1250000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-72441642529/10000000000) (-27181299791/5000000000) hw hi19 (by norm_num)
  have hZI := isub (24851978239/5000000000) (68770347481/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13671592389/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (45102963591/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2949528101/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (1720984791/500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13671592389/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2949528101/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (19/32) (7073/512) (382253/2097152) (13671592389/10000000000) (2949528101/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1317483517/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1627073569/2500000000) := imul_px (-1317483517/2000000000) (-1627073569/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-393982509/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-708887051/10000000000) := imul_px (-393982509/5000000000) (-708887051/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (682516483/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (872926431/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-393982509/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-708887051/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4354156839/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-169281713/400000000) := imul_px (-4354156839/10000000000) (-169281713/400000000) hp3 hc3 (by norm_num)
  have hi3 : (175612221/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2931363307/10000000000) := imul_nn (175612221/625000000) (2931363307/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-117696803/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-740337101/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1010915259/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (69452383/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (26092333/62500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2143760309/5000000000) := imul_nn (26092333/62500000) (2143760309/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (92674629/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (259491139/2500000000) := imul_nn (92674629/1000000000) (259491139/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (404149857/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3547183517/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (368572101/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (815110203/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-951445571/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-369650589/1000000000) := imul_px (-951445571/2500000000) (-369650589/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-40564647/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-541543563/10000000000) := imul_px (-40564647/625000000) (-541543563/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-143145857/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-149322373/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (287442807/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2718897249/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt66.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (740574117/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3089809067/10000000000) := imul_nn (740574117/2500000000) (3089809067/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1621983849/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-747821737/5000000000) := imul_px (-1621983849/10000000000) (-747821737/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (29871413/125000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1470243347/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (677558607/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (48930151/400000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-8853789/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23022919/1250000000) := imul_px (-8853789/312500000) (-23022919/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3042664059/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (392998219/1250000000) := imul_nn (3042664059/10000000000) (392998219/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (131649487/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1378151671/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1860111333/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4367239527/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2756406541/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2638149599/10000000000) := imul_px (-2756406541/10000000000) (-2638149599/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1018439833/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-36079569/400000000) := imul_px (-1018439833/10000000000) (-36079569/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-650014749/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (118153743/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2701782833/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1732625151/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (240197427/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (134851127/1250000000) := imul_nn (240197427/2500000000) (134851127/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-504871293/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1202564461/5000000000) := imul_px (-504871293/2000000000) (-1202564461/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (310774959/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1196962759/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (2772287/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (53006069/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2356666039/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (616804873/2500000000) := imul_nn (2356666039/10000000000) (616804873/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (616554871/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (90633577/1250000000) := imul_nn (616554871/10000000000) (90633577/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1333720499/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3664182251/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (793981239/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (446297499/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-18064029/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (987561/625000000) := imul_px (-18064029/2500000000) (987561/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2318491371/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (301055561/1250000000) := imul_nn (2318491371/10000000000) (301055561/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1297592441/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3679983227/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (311247261/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1048408621/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2154569771/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-204254521/1000000000) := imul_px (-2154569771/10000000000) (-204254521/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (46145673/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (849128761/10000000000) := imul_nn (46145673/625000000) (849128761/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (440615111/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1637438017/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1925401689/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1008552649/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (9031186687618769079/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7232900693108306357/204800000000000000) := imul_nn (9031186687618769079/256000000000000000) (7232900693108306357/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (506163/131072) (511309/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7949/2048) (2573/131072) (by norm_num) hx13
  have hc13r : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1450516813/2000000000) := cos_encl2 _ (7949/2048) (isub (-1503733493/2000000000) (-1450516813/2000000000) (imul_py (-3693168677/5000000000) (-28847321/39062500) pt87.1 hd13.1 (by norm_num)) (imul_nx (-132330111/10000000000) (132330111/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6594773841/10000000000) := sin_encl2 _ (7949/2048) (iadd (-6886066681/10000000000) (-6594773841/10000000000) (imul_py (-3370534843/5000000000) (-1684942709/2500000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-28999399/2000000000) (28999399/2000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1503733493/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1450516813/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6886066681/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6594773841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-819798917/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1519438947/10000000000) := imul_px (-819798917/5000000000) (-1519438947/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1501646411/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1381625657/10000000000) := imul_px (-1501646411/10000000000) (-1381625657/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1198982723/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (11799907/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2349156967/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (915284397/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-47937123/10000000000) (121771683/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (3231008469/1000000000) (12602590191/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-10657385921/5000000000) (-19752706311/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (437895029/400000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (6228948237/2000000000) := iadd (437895029/400000000) (6228948237/2000000000) (iadd (32262147567/10000000000) (6362180937/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2063605579/1250000000) (812367133/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-743668573/5000000000) (-11470493/125000000) hM hI13 (by norm_num)
  have f3 := icmul (-19521403343/10000000000) (-17961133541/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (2369928349/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (4526694951/2000000000) := isub (2369928349/10000000000) (4526694951/2000000000) (isub (-1948900649/1250000000) (778017853/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (296765419/5000000000) (666086621/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-20676233957/10000000000) (-9501374879/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-20082703119/10000000000) (-18336663137/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5643923257/2500000000) (-20898220829/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (269848761/5000000000) (122008771/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-23185736883/10000000000) (-21437918351/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1898341028691/10000000000) (-947009353637/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12894287109/5000000000) (6023956299/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (287784579017/10000000000) (77812895971/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-4522926179/10000000000) (-3563015579/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (141630826419/5000000000) (61537713661/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-98768657/200000000) (-783683281/2000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (3271031051/125000000) (285063699259/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-290002132109/10000000000) (-53120180097/2000000000) g3 g4 (by norm_num)
  have hPR2 : (10965743559/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (43158455363/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11229899497/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (32523773323/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10965743559/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11229899497/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (39/64) (28199/2048) (914653/4194304) (10965743559/5000000000) (11229899497/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt90.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-657926349/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6499624303/10000000000) := imul_px (-657926349/1000000000) (-6499624303/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-85798567/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-77944683/1000000000) := imul_px (-85798567/1000000000) (-77944683/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (342073651/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3500375697/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-85798567/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-77944683/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt91.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-275058141/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-13373041/31250000) := imul_px (-275058141/625000000) (-13373041/31250000) hp3 hc3 (by norm_num)
  have hi3 : (1369241181/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1429679921/5000000000) := imul_nn (1369241181/5000000000) (1429679921/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-490096873/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-778997423/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (470124173/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (519978253/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4152515957/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1066676291/2500000000) := imul_nn (4152515957/10000000000) (1066676291/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1014570983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1127360387/10000000000) := imul_nn (1014570983/10000000000) (1127360387/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3172322211/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3487707741/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (115802707/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3207273399/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt93.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3791126813/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3679916953/10000000000) := imul_px (-3791126813/10000000000) (-3679916953/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-741582243/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-631779493/10000000000) := imul_px (-741582243/10000000000) (-631779493/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-309402301/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-48052303/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (269185679/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1287746953/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt94.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt94.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3004213743/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3130803207/10000000000) := imul_nn (3004213743/10000000000) (3130803207/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1538272777/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-706379561/5000000000) := imul_px (-1538272777/10000000000) (-706379561/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2385409141/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (587718799/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (123042531/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18167731/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-187344497/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-27382101/1000000000) := imul_px (-187344497/5000000000) (-27382101/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3033354907/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3137032059/10000000000) := imul_nn (3033354907/10000000000) (3137032059/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2010720147/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (532954597/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1824283781/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4299766843/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-545126547/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2605352177/10000000000) := imul_px (-545126547/2000000000) (-2605352177/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-138111769/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-24643351/250000000) := imul_px (-138111769/1250000000) (-24643351/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-178728147/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (7427601/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (254367341/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3314032803/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt97.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt97.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (16271203/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1160719073/10000000000) := imul_nn (16271203/156250000) (1160719073/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1244943919/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-473853307/2000000000) := imul_px (-1244943919/5000000000) (-473853307/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (81611101/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1220139881/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (13446393/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (236191567/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt98.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (145679047/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2443722693/10000000000) := imul_nn (145679047/625000000) (2443722693/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (698227739/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (161954953/2000000000) := imul_nn (698227739/10000000000) (161954953/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (664327289/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1831931287/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (752013311/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1754541033/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-160503721/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-4347829/625000000) := imul_px (-160503721/10000000000) (-4347829/625000000) hp11 hc11 (by norm_num)
  have hi11 : (46287579/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2407415463/10000000000) := imul_nn (46287579/200000000) (2407415463/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (499361087/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (359429731/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3066392261/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (260122281/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-87275731/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1035904947/5000000000) := imul_px (-87275731/400000000) (-1035904947/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (659951651/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (153732897/2000000000) := imul_nn (659951651/10000000000) (153732897/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (1968201/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (190310927/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (465792989/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4930620981/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt101.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt101.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-790942897/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-365558289/2500000000) := imul_px (-790942897/5000000000) (-365558289/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-312397179/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1442360583/10000000000) := imul_px (-312397179/2000000000) (-1442360583/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-633486817/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (3012713/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2164358017/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1744130199/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (930234720472427621/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (931257355188299637/25600000000000000) := imul_nn (930234720472427621/25600000000000000) (931257355188299637/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5160423/1048576) (5202457/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (1265/256) (21017/1048576) (by norm_num) hx14
  have hc14r : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2465406021/10000000000) := cos_encl2 _ (1265/256) (isub (2074549207/10000000000) (2465406021/10000000000) (imul_nn (2269749607/10000000000) (2270205621/10000000000) pt102.1 hd14.1 (by norm_num)) (imul_nx (-488001/25000000) (488001/25000000) pt102.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1938288167/2000000000) := sin_encl2 _ (1265/256) (iadd (-1223050279/1250000000) (-1938288167/2000000000) (imul_py (-9738899653/10000000000) (-4868471707/5000000000) pt102.2 hd14.1 (by norm_num)) (imul_px (-45502579/10000000000) (45502579/10000000000) pt102.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2074549207/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2465406021/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1223050279/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1938288167/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (415433609/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (514487919/10000000000) := imul_nn (415433609/10000000000) (514487919/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1020918399/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1940734997/10000000000) := imul_px (-1020918399/5000000000) (-1940734997/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-34061601/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (574742179/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (122521219/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1547525401/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-233489011/10000000000) (43242267/1250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (210874991/1250000000) (21331368199/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (2908035263/5000000000) (3601415433/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (7269581443/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (28880137201/10000000000) := iadd (7269581443/10000000000) (28880137201/10000000000) (iadd (1453510917/10000000000) (4335461267/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2934445179/2500000000) (792234947/1000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-125736439/2000000000) (-47859851/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-7146428793/2500000000) (-13585144979/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (15480369093/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (37136746837/10000000000) := isub (15480369093/10000000000) (37136746837/10000000000) (isub (-2337984173/2000000000) (1710206333/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-104505359/5000000000) (-162278753/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-28145045317/10000000000) (-6680515891/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-5670811207/2000000000) (-26884342317/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1430030803/2500000000) (7091793923/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (94762451/1250000000) (4147481/50000000) hM hi14 (by norm_num)
  have hYI := isub (1222656753/2500000000) (1266738863/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1902511682511/10000000000) (-1898184778689/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12908477783/5000000000) (30152893067/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-97881927641/10000000000) (-15771395063/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-769591083/1250000000) (-2505193459/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-20807731261/2000000000) (-83867362233/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (536261551/5000000000) (1551329921/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (368387363077/10000000000) (194230918099/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-48423664137/1250000000) (-91709008289/2500000000) g3 g4 (by norm_num)
  have hPR2 : (5023118721/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (4255795473/1000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5003816583/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (6501577103/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5023118721/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5003816583/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (39/64) (14115/1024) (3501117/16777216) (5023118721/2500000000) (5003816583/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3521/256) ≤ t) (h4 : t ≤ (28199/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3521/256) ≤ t ∧ t ≤ (28199/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (1220285611374144147/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9773028672317478983/1024000000000000000) := imul_nn (1220285611374144147/128000000000000000) (9773028672317478983/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1703911/524288) (1709593/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6667/2048) (2841/524288) (by norm_num) hx2
  have hc2r : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2482261039/2500000000) := cos_encl2 _ (6667/2048) (isub (-4970747119/5000000000) (-2482261039/2500000000) (imul_py (-9935342131/10000000000) (-9935196263/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-6152107/10000000000) (6152107/10000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1081477041/10000000000) := sin_encl2 _ (6667/2048) (iadd (-1189168529/10000000000) (-1081477041/10000000000) (imul_py (-14191639/125000000) (-22706289/200000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-53837409/10000000000) (53837409/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4970747119/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2482261039/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1189168529/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1081477041/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-260658321/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-402386689/625000000) := imul_px (-260658321/400000000) (-402386689/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-779477071/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-70125093/1000000000) := imul_px (-779477071/10000000000) (-70125093/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (139341679/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (222613311/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-779477071/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-70125093/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (1934106934198566869/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30979767928177102801/2048000000000000000) := imul_nn (1934106934198566869/128000000000000000) (30979767928177102801/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2667407/1048576) (2685041/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5227/2048) (8817/1048576) (by norm_num) hx3
  have hc3r : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8266010411/10000000000) := cos_encl2 _ (5227/2048) (isub (-4179888357/5000000000) (-8266010411/10000000000) (imul_py (-1039130063/1250000000) (-8312746621/10000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-4673621/1000000000) (4673621/1000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (562807993/1000000000) := sin_encl2 _ (5227/2048) (iadd (5488082261/10000000000) (562807993/1000000000) (imul_nn (5557982849/10000000000) (2779089671/5000000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-17475147/2500000000) (17475147/2500000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4179888357/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8266010411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5488082261/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (562807993/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-535006489/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1040004023/2500000000) := imul_px (-535006489/1250000000) (-1040004023/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1380987283/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (720368351/2500000000) := imul_nn (1380987283/5000000000) (720368351/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-796509937/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-149550779/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (396499499/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1090111237/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (2440571222749925559/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1954605734462243761/102400000000000000) := imul_nn (2440571222749925559/128000000000000000) (1954605734462243761/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (227965/1048576) (250243/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (467/2048) (11139/1048576) (by norm_num) hx4
  have hc4r : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1220644517/1250000000) := cos_encl2 _ (467/2048) (isub (4858289331/5000000000) (1220644517/1250000000) (imul_nn (4870296291/5000000000) (1217642777/1250000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-150087/62500000) (150087/62500000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (147752729/625000000) := sin_encl2 _ (467/2048) (iadd (2156956229/10000000000) (147752729/625000000) (imul_nn (2260436171/10000000000) (1130281861/5000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-51739971/5000000000) (51739971/5000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4858289331/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1220644517/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2156956229/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (147752729/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2042658347/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4195647729/10000000000) := imul_nn (2042658347/5000000000) (4195647729/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (113361009/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1015723077/10000000000) := imul_nn (113361009/1250000000) (1015723077/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3288806757/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3597444613/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2889385567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3195945551/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (5666830889677181007/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4538453969275428301/204800000000000000) := imul_nn (5666830889677181007/256000000000000000) (4538453969275428301/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3446145/1048576) (3471999/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1689/512) (12927/1048576) (by norm_num) hx5
  have hc5r : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-985658451/1000000000) := cos_encl2 _ (1689/512) (isub (-9895943949/10000000000) (-985658451/1000000000) (imul_py (-9876639501/10000000000) (-4937944479/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-18852/9765625) (18852/9765625) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-361001041/2500000000) := sin_encl2 _ (1689/512) (iadd (-843822253/5000000000) (-361001041/2500000000) (imul_py (-1565883833/10000000000) (-1565764837/10000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-121760673/10000000000) (121760673/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9895943949/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-985658451/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-843822253/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-361001041/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-148450791/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3604707531/10000000000) := imul_px (-148450791/400000000) (-3604707531/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-316458141/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-66011871/1250000000) := imul_px (-316458141/5000000000) (-66011871/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-211231509/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-3631459/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (451293857/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2667850583/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (6308785091148693041/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10105165054557404011/409600000000000000) := imul_nn (6308785091148693041/256000000000000000) (10105165054557404011/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6075421/1048576) (6104035/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5947/1024) (14307/1048576) (by norm_num) hx6
  have hc6r : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8952796733/10000000000) := cos_encl2 _ (5947/1024) (isub (8827030837/10000000000) (8952796733/10000000000) (imul_nn (4444750009/5000000000) (17363921/19531250) pt66.1 hd6.1 (by norm_num)) (imul_nx (-62469181/10000000000) (62469181/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114177059/2500000000) := sin_encl2 _ (5947/1024) (iadd (-4699737553/10000000000) (-1114177059/2500000000) (imul_py (-4578435981/10000000000) (-286125613/625000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-30325393/2500000000) (30325393/2500000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8827030837/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8952796733/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4699737553/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1114177059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (720128363/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3004505387/10000000000) := imul_nn (720128363/2500000000) (3004505387/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-788601999/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1454351781/10000000000) := imul_px (-788601999/5000000000) (-1454351781/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1229025217/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2997242469/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (679265287/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (606749401/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (6851549634820468459/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13718180073308974149/512000000000000000) := imul_nn (6851549634820468459/256000000000000000) (13718180073308974149/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1710355/1048576) (1741549/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3371/2048) (15597/1048576) (by norm_num) hx7
  have hc7r : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-602881793/10000000000) := cos_encl2 _ (3371/2048) (isub (-449806659/5000000000) (-602881793/10000000000) (imul_py (-93911139/1250000000) (-751205999/10000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-74162103/5000000000) (74162103/5000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9982913317/10000000000) := sin_encl2 _ (3371/2048) (iadd (2489865039/2500000000) (9982913317/10000000000) (imul_nn (398825407/400000000) (4985869149/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-11175019/10000000000) (11175019/10000000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-449806659/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-602881793/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2489865039/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9982913317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-137418281/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-89333771/5000000000) := imul_px (-137418281/5000000000) (-89333771/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (590308843/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3049832091/10000000000) := imul_nn (590308843/2000000000) (3049832091/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (136450867/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2818574927/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1815404751/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4263330893/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (7321713668251410421/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58638172033854820673/2048000000000000000) := imul_nn (7321713668251410421/256000000000000000) (58638172033854820673/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3636055/1048576) (3669161/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3567/1024) (16553/1048576) (by norm_num) hx8
  have hc8r : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-292731931/312500000) := cos_encl2 _ (3567/1024) (isub (-1894884547/2000000000) (-292731931/312500000) (imul_py (-588844327/625000000) (-1884067059/2000000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-52913503/10000000000) (52913503/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3202742379/10000000000) := sin_encl2 _ (3567/1024) (iadd (-3500619143/10000000000) (-3202742379/10000000000) (imul_py (-3351889587/10000000000) (-670294387/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-37182389/2500000000) (37182389/2500000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1894884547/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-292731931/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3500619143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3202742379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2668287129/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-255380983/1000000000) := imul_px (-2668287129/10000000000) (-255380983/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-197176277/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-87315327/1000000000) := imul_px (-197176277/2000000000) (-87315327/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-485073257/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (264765097/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2644928117/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3390177623/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (1934106934199383741/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61959535856329193089/2048000000000000000) := imul_nn (1934106934199383741/64000000000000000) (61959535856329193089/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5334815/1048576) (5370081/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5227/1024) (17633/1048576) (by norm_num) hx9
  have hc9r : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3976727669/10000000000) := cos_encl2 _ (5227/1024) (isub (3665388991/10000000000) (3976727669/10000000000) (imul_nn (1910394089/5000000000) (1910664241/5000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-155399187/10000000000) (155399187/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4587753699/5000000000) := sin_encl2 _ (5227/1024) (iadd (-9305333991/10000000000) (-4587753699/5000000000) (imul_py (-9241073999/10000000000) (-923976739/1000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-8032499/1250000000) (8032499/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3665388991/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3976727669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9305333991/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4587753699/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (58022749/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1042400513/10000000000) := imul_nn (58022749/625000000) (1042400513/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2439162479/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2323958147/10000000000) := imul_px (-2439162479/10000000000) (-2323958147/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (443290727/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (130716561/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (102882819/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (266554869/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (810740211242874031/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32465298518682128331/1024000000000000000) := imul_nn (810740211242874031/25600000000000000) (32465298518682128331/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (132917/524288) (151243/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (555/2048) (9163/524288) (by norm_num) hx10
  have hc10r : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4840915897/5000000000) := cos_encl2 _ (555/2048) (isub (9586791283/10000000000) (4840915897/5000000000) (imul_nn (9633575789/10000000000) (1204380911/1250000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-23392253/5000000000) (23392253/5000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (177831573/625000000) := sin_encl2 _ (555/2048) (iadd (2508112211/10000000000) (177831573/625000000) (imul_nn (107060171/400000000) (167307069/625000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-1315563/78125000) (1315563/78125000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9586791283/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4840915897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2508112211/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (177831573/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1136692413/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2380032191/10000000000) := imul_nn (1136692413/5000000000) (2380032191/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (594766703/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (139889187/2000000000) := imul_nn (594766703/10000000000) (139889187/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2716675553/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3687197801/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (800532341/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1765665411/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (4221494627759882557/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67618248797666417337/2048000000000000000) := imul_nn (4221494627759882557/128000000000000000) (67618248797666417337/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (410055/262144) (419641/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3241/2048) (4793/262144) (by norm_num) hx11
  have hc11r : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65616113/10000000000) := cos_encl2 _ (3241/2048) (isub (-300055237/10000000000) (65616113/10000000000) (imul_py (-1465367/125000000) (-29302441/2500000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-182825877/10000000000) (182825877/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000291249/2000000000) := sin_encl2 _ (3241/2048) (iadd (1249437257/1250000000) (2000291249/2000000000) (imul_nn (499882073/500000000) (9999312841/10000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-535851/2500000000) (535851/2500000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-300055237/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (65616113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1249437257/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000291249/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-69598971/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (15219911/10000000000) := imul_px (-69598971/10000000000) (15219911/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (279153919/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (18559011/80000000) := imul_nn (279153919/1250000000) (18559011/80000000) hp11 hs11 (by norm_num)
  have hS11 : (1323538291/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (231401107/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3033763693/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2042770893/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (8749356313900248823/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70071882617396993707/2048000000000000000) := imul_nn (8749356313900248823/256000000000000000) (70071882617396993707/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2895373/1048576) (2935283/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2847/1024) (19955/1048576) (by norm_num) hx12
  have hc12r : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4642672121/5000000000) := cos_encl2 _ (2847/1024) (isub (-9421587537/10000000000) (-4642672121/5000000000) (imul_py (-2338578209/2500000000) (-9352618943/10000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-67274701/10000000000) (67274701/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3713103681/10000000000) := sin_encl2 _ (2847/1024) (iadd (52444183/156250000) (3713103681/10000000000) (imul_nn (3534445627/10000000000) (1767542883/5000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-35603583/2000000000) (35603583/2000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9421587537/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4642672121/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (52444183/156250000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3713103681/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2072518161/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1964759523/10000000000) := imul_px (-2072518161/10000000000) (-1964759523/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (277427/3906250) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (816791733/10000000000) := imul_nn (277427/3906250) (816791733/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (574558421/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1737658189/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3743976813/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4902333519/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-678772731/10000000000) (-215459407/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (6436788261/1250000000) (67500440871/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6217554483/2500000000) (-5894278569/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (1037812617/400000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (10926966797/2500000000) := iadd (1037812617/400000000) (10926966797/2500000000) (iadd (50815533357/10000000000) (8410622683/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7902422657/10000000000) (2392589027/1000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1914974031/10000000000) (-175498913/1250000000) hM hI12 (by norm_num)
  have f3 := icmul (1664562/1953125) (2450375199/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-99017367/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (17318306861/10000000000) := isub (-99017367/2000000000) (17318306861/10000000000) (isub (9306413961/10000000000) (25840864301/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (736784821/10000000000) (809577407/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (976820467/1000000000) (11246440469/10000000000) hT hi12 (by norm_num)
  have hY := iadd (10504989491/10000000000) (3014004469/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28536591613/10000000000) (-27023118283/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-319059271/10000000000) (-832281/31250000) hM hi12 (by norm_num)
  have hYI := isub (-28270261693/10000000000) (-6676014753/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1898306849003/10000000000) (-1893984527587/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30086669921/10000000000) (17211303711/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (372122413699/10000000000) (393427541971/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2136794771/10000000000) (1405805059/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (37425920847/1000000000) (396239152089/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-111471061/156250000) (-1477826781/2500000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-155052134097/10000000000) (-16814158257/1250000000) hw hi12 (by norm_num)
  have hZI := isub (15922389769/1250000000) (149140826973/10000000000) g3 g4 (by norm_num)
  have hPR2 : (351817637/156250000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (20603516611/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (343537997/250000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (4061142237/1250000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (351817637/156250000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (343537997/250000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (39/64) (5/8) (28199/2048) (230661/1048576) (351817637/156250000) (343537997/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28199/2048) ≤ t) (h4 : t ≤ (14115/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28199/2048) ≤ t ∧ t ≤ (14115/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp105 rp106 h1 h2
  have hx2r : (9773028672291817893/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (978377245361617191/102400000000000000) := imul_nn (9773028672291817893/1024000000000000000) (978377245361617191/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3419183/1048576) (3430353/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6689/2048) (5585/1048576) (by norm_num) hx2
  have hc2r : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9915817259/10000000000) := cos_encl2 _ (6689/2048) (isub (-992918837/1000000000) (-9915817259/10000000000) (imul_py (-9922573189/10000000000) (-248060811/250000000) pt90.1 hd2.1 (by norm_num)) (imul_nx (-6615181/10000000000) (6615181/10000000000) pt90.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-148640367/1250000000) := sin_encl2 _ (6689/2048) (iadd (-258968237/2000000000) (-148640367/1250000000) (imul_py (-124199087/1000000000) (-1241973251/10000000000) pt90.2 hd2.1 (by norm_num)) (imul_nx (-10570063/2000000000) (10570063/2000000000) pt90.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-992918837/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9915817259/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-258968237/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-148640367/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1301678353/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1285922089/2000000000) := imul_px (-1301678353/2000000000) (-1285922089/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-424371731/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-9638133/125000000) := imul_px (-424371731/5000000000) (-9638133/125000000) hp2 hs2 (by norm_num)
  have hS2 : (698321647/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (714077911/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-424371731/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-9638133/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp107 rp108 h1 h2
  have hx3r : (15489883964062876211/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3101382490912584177/204800000000000000) := imul_nn (15489883964062876211/1024000000000000000) (3101382490912584177/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2684845/1048576) (2702419/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5261/2048) (8787/1048576) (by norm_num) hx3
  have hc3r : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1044806971/1250000000) := cos_encl2 _ (5261/2048) (isub (-211239487/250000000) (-1044806971/1250000000) (imul_py (-8404165167/10000000000) (-8403870081/10000000000) pt91.1 hd3.1 (by norm_num)) (imul_px (-45414313/10000000000) (45414313/10000000000) pt91.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5489836657/10000000000) := sin_encl2 _ (5261/2048) (iadd (5348793633/10000000000) (5489836657/10000000000) (imul_nn (2709610001/5000000000) (338713143/625000000) pt91.2 hd3.1 (by norm_num)) (imul_nx (-70426369/10000000000) (70426369/10000000000) pt91.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-211239487/250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1044806971/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5348793633/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5489836657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4326029277/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-841308171/2000000000) := imul_px (-4326029277/10000000000) (-841308171/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1345937549/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2810695391/10000000000) := imul_nn (1345937549/5000000000) (2810695391/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-417210521/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-6361513/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (460782909/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2039644751/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp109 rp110 h1 h2
  have hx4r : (19546057344596748321/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (195675449072198097/10240000000000000) := imul_nn (19546057344596748321/1024000000000000000) (195675449072198097/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (15623/65536) (17017/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (255/1024) (697/65536) (by norm_num) hx4
  have hc4r : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2429436837/2500000000) := cos_encl2 _ (255/1024) (isub (4832387921/5000000000) (2429436837/2500000000) (imul_nn (9690987539/10000000000) (9691535651/10000000000) pt92.1 hd4.1 (by norm_num)) (imul_px (-26211697/10000000000) (26211697/10000000000) pt92.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (513529901/2000000000) := sin_encl2 _ (255/1024) (iadd (1180681933/5000000000) (513529901/2000000000) (imul_nn (9626707/39062500) (2464576379/10000000000) pt92.2 hd4.1 (by norm_num)) (imul_px (-51536563/5000000000) (51536563/5000000000) pt92.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4832387921/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2429436837/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1180681933/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (513529901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4063536299/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1043819577/2500000000) := imul_nn (4063536299/10000000000) (1043819577/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (992830867/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (220640667/2000000000) := imul_nn (992830867/10000000000) (220640667/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (3229115257/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (110597719/312500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2835962503/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1571424043/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp111 rp112 h1 h2
  have hx5r : (45384539692702876233/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (454344322680397677/20480000000000000) := imul_nn (45384539692702876233/2048000000000000000) (454344322680397677/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1735845/524288) (1748827/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (3403/1024) (6491/524288) (by norm_num) hx5
  have hc5r : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392494031/400000000) := cos_encl2 _ (3403/1024) (isub (-9857836219/10000000000) (-392494031/400000000) (imul_py (-9835470391/10000000000) (-9834716603/10000000000) pt93.1 hd5.1 (by norm_num)) (imul_nx (-5591457/2500000000) (5591457/2500000000) pt93.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1684614649/10000000000) := sin_encl2 _ (3403/1024) (iadd (-120518197/625000000) (-1684614649/10000000000) (imul_py (-1806522127/10000000000) (-903191837/5000000000) pt93.2 hd5.1 (by norm_num)) (imul_nx (-4870761/400000000) (4870761/400000000) pt93.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9857836219/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-392494031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-120518197/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1684614649/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-231061141/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-5607079/15625000) := imul_px (-231061141/625000000) (-5607079/15625000) hp5 hc5 (by norm_num)
  have hi5 : (-361582923/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-154022499/2500000000) := imul_px (-361582923/5000000000) (-154022499/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-467862999/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1543861/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2112796657/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (252675809/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp113 rp114 h1 h2
  have hx6r : (50525825272735585079/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1011627396326662347/40960000000000000) := imul_nn (50525825272735585079/2048000000000000000) (1011627396326662347/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1526007/262144) (1533193/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5975/1024) (3593/262144) (by norm_num) hx6
  have hc6r : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4535789123/5000000000) := cos_encl2 _ (5975/1024) (isub (279747989/312500000) (4535789123/5000000000) (imul_nn (9011333689/10000000000) (1802436041/2000000000) pt94.1 hd6.1 (by norm_num)) (imul_nx (-59398041/10000000000) (59398041/10000000000) pt94.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4209730009/10000000000) := sin_encl2 _ (5975/1024) (iadd (-4457182691/10000000000) (-4209730009/10000000000) (imul_py (-4333659881/10000000000) (-4333252819/10000000000) pt94.2 hd6.1 (by norm_num)) (imul_px (-12352281/1000000000) (12352281/1000000000) pt94.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (279747989/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4535789123/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4457182691/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4209730009/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (730318369/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3044367757/10000000000) := imul_nn (730318369/2500000000) (3044367757/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1495804027/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1373755699/10000000000) := imul_px (-1495804027/10000000000) (-1373755699/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2453410477/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (598992841/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61699263/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1153002391/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp115 rp116 h1 h2
  have hx7r : (54872720293184433421/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1373326087696415973/51200000000000000) := imul_nn (54872720293184433421/2048000000000000000) (1373326087696415973/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1741209/1048576) (1772135/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3431/2048) (15463/1048576) (by norm_num) hx7
  have hc7r : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-112036253/1250000000) := cos_encl2 _ (3431/2048) (isub (-297431989/2500000000) (-112036253/1250000000) (imul_py (-521532849/5000000000) (-521476141/5000000000) pt95.1 hd7.1 (by norm_num)) (imul_px (-73331129/5000000000) (73331129/5000000000) pt95.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992166733/2000000000) := sin_encl2 _ (3431/2048) (iadd (992898879/1000000000) (1992166733/2000000000) (imul_nn (2486092633/2500000000) (9945451923/10000000000) pt95.2 hd7.1 (by norm_num)) (imul_nx (-7690871/5000000000) (7690871/5000000000) pt95.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-297431989/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-112036253/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (992898879/1000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1992166733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-363468097/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-132810393/5000000000) := imul_px (-363468097/10000000000) (-132810393/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (367814231/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1521543321/5000000000) := imul_nn (367814231/1250000000) (1521543321/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (104497119/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2729343419/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1779753239/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4196089033/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (58638172033803329299/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5870263472164692321/204800000000000000) := imul_nn (58638172033803329299/2048000000000000000) (5870263472164692321/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3669151/1048576) (3702625/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7199/2048) (16737/1048576) (by norm_num) hx8
  have hc8r : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4625483097/5000000000) := cos_encl2 _ (7199/2048) (isub (-936864587/1000000000) (-4625483097/5000000000) (imul_py (-1862079809/2000000000) (-9309213019/10000000000) pt96.1 hd8.1 (by norm_num)) (imul_nx (-2329873/400000000) (2329873/400000000) pt96.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1750049833/5000000000) := sin_encl2 _ (7199/2048) (iadd (-3797783133/10000000000) (-1750049833/5000000000) (imul_py (-3649173829/10000000000) (-364870897/1000000000) pt96.2 hd8.1 (by norm_num)) (imul_nx (-18576163/1250000000) (18576163/1250000000) pt96.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-936864587/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4625483097/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3797783133/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1750049833/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-263849713/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1261030459/5000000000) := imul_px (-263849713/1000000000) (-1261030459/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-21391437/200000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-954220823/10000000000) := imul_px (-21391437/200000000) (-954220823/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2194219/40000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (207282501/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (622483657/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (324186821/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp119 rp120 h1 h2
  have hx9r : (15489883964069418379/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6202764981822664353/204800000000000000) := imul_nn (15489883964069418379/512000000000000000) (6202764981822664353/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2684845/524288) (2702419/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5261/1024) (8787/524288) (by norm_num) hx9
  have hc9r : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4278666183/10000000000) := cos_encl2 _ (5261/1024) (isub (3972751191/10000000000) (4278666183/10000000000) (imul_nn (825083789/2000000000) (4125998429/10000000000) pt97.1 hd9.1 (by norm_num)) (imul_nx (-76333877/5000000000) (76333877/5000000000) pt97.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2259673319/2500000000) := sin_encl2 _ (5261/1024) (iadd (-57364219/62500000) (-2259673319/2500000000) (imul_py (-1138640479/1250000000) (-2276961121/2500000000) pt97.2 hd9.1 (by norm_num)) (imul_px (-8643901/1250000000) (8643901/1250000000) pt97.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3972751191/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (4278666183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-57364219/62500000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2259673319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1006212201/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (280386551/2500000000) := imul_nn (1006212201/10000000000) (280386551/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2405857127/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-14308163/62500000) := imul_px (-2405857127/10000000000) (-14308163/62500000) hp9 hs9 (by norm_num)
  have hS9 : (457657451/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (265765741/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (84077501/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (95256213/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp121 rp122 h1 h2
  have hx10r : (6493059703731270889/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3250098858762354987/102400000000000000) := imul_nn (6493059703731270889/204800000000000000) (3250098858762354987/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (301991/1048576) (339033/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (313/1024) (18521/1048576) (by norm_num) hx10
  have hc10r : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9589625947/10000000000) := cos_encl2 _ (313/1024) (isub (9481833027/10000000000) (9589625947/10000000000) (imul_nn (1906997137/2000000000) (9536473289/10000000000) pt98.1 hd10.1 (by norm_num)) (imul_px (-26576329/5000000000) (26576329/5000000000) pt98.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3177707977/10000000000) := sin_encl2 _ (313/1024) (iadd (355044133/1250000000) (3177707977/10000000000) (imul_nn (3008795811/10000000000) (300926523/1000000000) pt98.2 hd10.1 (by norm_num)) (imul_px (-168442747/10000000000) (168442747/10000000000) pt98.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9481833027/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9589625947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (355044133/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3177707977/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (56212383/250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2357365727/10000000000) := imul_nn (56212383/250000000) (2357365727/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (84194171/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (156231743/2000000000) := imul_nn (84194171/1250000000) (156231743/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2706152771/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (14399197/39062500) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (757630869/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (346744169/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp123 rp124 h1 h2
  have hx11r : (33809124398807420683/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6769258355112319449/204800000000000000) := imul_nn (33809124398807420683/1024000000000000000) (6769258355112319449/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1678553/1048576) (1717031/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (829/512) (19239/1048576) (by norm_num) hx11
  have hc11r : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37488789/1250000000) := cos_encl2 _ (829/512) (isub (-26660709/400000000) (-37488789/1250000000) (imul_py (-48325469/1000000000) (-483173347/10000000000) pt99.1 hd11.1 (by norm_num)) (imul_px (-36652607/2000000000) (36652607/2000000000) pt99.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2499295763/2500000000) := sin_encl2 _ (829/512) (iadd (1995553711/2000000000) (2499295763/2500000000) (imul_nn (9986635187/10000000000) (499415821/500000000) pt99.2 hd11.1 (by norm_num)) (imul_nx (-1108329/1250000000) (1108329/1250000000) pt99.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-26660709/400000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-37488789/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1995553711/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2499295763/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-154601359/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-67007077/10000000000) := imul_px (-154601359/10000000000) (-67007077/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2229270161/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (289860649/1250000000) := imul_nn (2229270161/10000000000) (289860649/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (637887853/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (723837471/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (298690103/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4052606037/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp125 rp126 h1 h2
  have hx12r : (70071882617345389537/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (7014891472354044939/204800000000000000) := imul_nn (70071882617345389537/2048000000000000000) (7014891472354044939/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2934813/1048576) (2974691/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5771/2048) (19939/1048576) (by norm_num) hx12
  have hc12r : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1883676109/2000000000) := cos_encl2 _ (5771/2048) (isub (-9541068831/10000000000) (-1883676109/2000000000) (imul_py (-9480581691/10000000000) (-1895773537/2000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-3024357/500000000) (3024357/500000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1680623163/5000000000) := sin_encl2 _ (5771/2048) (iadd (375014849/1250000000) (1680623163/5000000000) (imul_nn (3180395013/10000000000) (636194021/2000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-180276221/10000000000) (180276221/10000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9541068831/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1883676109/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (375014849/1250000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1680623163/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-419760223/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-62278429/312500000) := imul_px (-419760223/2000000000) (-62278429/312500000) hp12 hc12 (by norm_num)
  have hi12 : (317409447/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (369695873/5000000000) := imul_nn (317409447/5000000000) (369695873/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (452750297/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1626277627/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (905429981/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4791997783/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (72329006931031431201/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (724085203611643989/20480000000000000) := imul_nn (72329006931031431201/2048000000000000000) (724085203611643989/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4090461/1048576) (4131235/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8029/2048) (20387/1048576) (by norm_num) hx13
  have hc13r : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6979529453/10000000000) := cos_encl2 _ (8029/2048) (isub (-90675233/125000000) (-6979529453/10000000000) (imul_py (-7117446669/10000000000) (-444756339/625000000) pt101.1 hd13.1 (by norm_num)) (imul_nx (-136571971/10000000000) (136571971/10000000000) pt101.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721168429/2500000000) := sin_encl2 _ (8029/2048) (iadd (-1790691029/2500000000) (-1721168429/2500000000) (imul_py (-878047843/1250000000) (-438940943/625000000) pt101.2 hd13.1 (by norm_num)) (imul_nx (-34595343/2500000000) (34595343/2500000000) pt101.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-90675233/125000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6979529453/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1790691029/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721168429/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-759870829/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-280957867/2000000000) := imul_px (-759870829/5000000000) (-280957867/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-375155881/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1385697457/10000000000) := imul_px (-375155881/2500000000) (-1385697457/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1066991361/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (55372073/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (5302741/25000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1703150163/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-17303773/2000000000) (416793501/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (1825341717/625000000) (11738263941/2500000000) hT hI13 (by norm_num)
  have e3 := icmul (-9878320777/5000000000) (-3652452271/2000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (9362307053/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (2910758791/1000000000) := iadd (9362307053/10000000000) (2910758791/1000000000) (iadd (29118948607/10000000000) (9473969853/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7353800323/5000000000) (190814651/625000000) hT hS13 (by norm_num)
  have f2 := imul_py (-266117213/2000000000) (-15908223/200000000) hM hI13 (by norm_num)
  have f3 := icmul (-4877026453/2500000000) (-18014066941/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (820375489/2000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (23891726293/10000000000) := isub (820375489/2000000000) (23891726293/10000000000) (isub (-1739023687/1250000000) (4383620481/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (131699/2500000) (296824543/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-20684864299/10000000000) (-19079727827/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-20158068299/10000000000) (-18486078741/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-20948392093/10000000000) (-3868520943/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (259818273/5000000000) (117236213/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-10767286579/5000000000) (-19862241261/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1902477502823/10000000000) (-949075299501/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (15059890747/5000000000) (34460449219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (26665017177/1000000000) (57825486289/2000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-206848643/400000000) (-2086845231/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (52295791139/2000000000) (284953740983/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-654637253/1250000000) (-4231194781/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (65756561451/2500000000) (142745124731/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-145363673743/5000000000) (-53451488117/2000000000) g3 g4 (by norm_num)
  have hPR2 : (10140746787/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (8202649721/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (760585077/625000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (32945824151/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10140746787/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (760585077/625000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (39/64) (5/8) (14115/1024) (878721/4194304) (10140746787/5000000000) (760585077/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14115/1024) ≤ t) (h4 : t ≤ (28261/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14115/1024) ≤ t ∧ t ≤ (28261/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (978377245359048261/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9794516234914864837/1024000000000000000) := imul_nn (978377245359048261/102400000000000000) (9794516234914864837/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3429851/1048576) (3441189/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3355/1024) (5669/1048576) (by norm_num) hx2
  have hc2r : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-990190731/1000000000) := cos_encl2 _ (3355/1024) (isub (-9916580901/10000000000) (-990190731/1000000000) (imul_py (-2477329129/2500000000) (-1981834339/2000000000) pt129.1 hd2.1 (by norm_num)) (imul_nx (-1452877/2000000000) (1452877/2000000000) pt129.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1290075763/10000000000) := sin_encl2 _ (3355/1024) (iadd (-698621229/5000000000) (-1290075763/10000000000) (imul_py (-134366893/1000000000) (-1343649291/10000000000) pt129.2 hd2.1 (by norm_num)) (imul_nx (-6696691/1250000000) (6696691/1250000000) pt129.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9916580901/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-990190731/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-698621229/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1290075763/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1642727387/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1622626651/2500000000) := imul_px (-1642727387/2500000000) (-1622626651/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-231459661/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-422809717/5000000000) := imul_px (-231459661/2500000000) (-422809717/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (857272613/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (877373349/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-231459661/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-422809717/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (1550691245453721747/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31047881890074580739/2048000000000000000) := imul_nn (1550691245453721747/102400000000000000) (31047881890074580739/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1351141/524288) (1359899/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5295/2048) (4379/524288) (by norm_num) hx3
  have hc3r : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4224292219/5000000000) := cos_encl2 _ (5295/2048) (isub (-8537066513/10000000000) (-4224292219/5000000000) (imul_py (-1698594719/2000000000) (-2123169339/2500000000) pt130.1 hd3.1 (by norm_num)) (imul_px (-22046459/5000000000) (22046459/5000000000) pt130.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (668760413/1250000000) := sin_encl2 _ (5295/2048) (iadd (2604013891/5000000000) (668760413/1250000000) (imul_nn (5278963473/10000000000) (5279147613/10000000000) pt130.2 hd3.1 (by norm_num)) (imul_nx (-70935691/10000000000) (70935691/10000000000) pt130.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8537066513/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4224292219/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2604013891/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (668760413/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4446497533/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-865103463/2000000000) := imul_px (-4446497533/10000000000) (-865103463/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1333206439/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2786569857/10000000000) := imul_nn (1333206439/5000000000) (2786569857/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1017407081/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-816023919/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (870287117/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1940950423/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (1956754490719409217/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1958903246981718179/102400000000000000) := imul_nn (1956754490719409217/102400000000000000) (1958903246981718179/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (271971/1048576) (294301/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (553/2048) (11165/1048576) (by norm_num) hx4
  have hc4r : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9666059831/10000000000) := cos_encl2 _ (553/2048) (isub (2402176891/2500000000) (9666059831/10000000000) (imul_nn (9637110529/10000000000) (4818828433/5000000000) pt131.1 hd4.1 (by norm_num)) (imul_px (-5680593/2000000000) (5680593/2000000000) pt131.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2770122193/10000000000) := sin_encl2 _ (553/2048) (iadd (2564731797/10000000000) (2770122193/10000000000) (imul_nn (2667351387/10000000000) (2667502603/10000000000) pt131.2 hd4.1 (by norm_num)) (imul_px (-10261959/1000000000) (10261959/1000000000) pt131.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2402176891/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9666059831/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2564731797/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2770122193/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (103210649/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2122005539/5000000000) := imul_nn (103210649/250000000) (2122005539/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (550974481/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1216258691/10000000000) := imul_nn (550974481/5000000000) (1216258691/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3111018879/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3427987159/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (710630799/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1578604557/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (4543443226798830441/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4548432484332525239/204800000000000000) := imul_nn (4543443226798830441/204800000000000000) (4548432484332525239/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3496733/1048576) (3522787/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6855/2048) (13027/1048576) (by norm_num) hx5
  have hc5r : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9763321431/10000000000) := cos_encl2 _ (6855/2048) (isub (-2453699311/2500000000) (-9763321431/10000000000) (imul_py (-9789437073/10000000000) (-4894340801/5000000000) pt132.1 hd5.1 (by norm_num)) (imul_nx (-25360171/10000000000) (25360171/10000000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959763597/5000000000) := sin_encl2 _ (6855/2048) (iadd (-2162923171/10000000000) (-959763597/5000000000) (imul_py (-2041303949/10000000000) (-127571651/625000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-60809611/5000000000) (60809611/5000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2453699311/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9763321431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2162923171/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-959763597/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3774574883/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3661529523/10000000000) := imul_px (-3774574883/10000000000) (-3661529523/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-831817029/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-719878531/10000000000) := imul_px (-831817029/10000000000) (-719878531/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-165889001/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-58385591/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2010706167/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2437330583/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (5058136981628162583/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10127382871975842929/409600000000000000) := imul_nn (5058136981628162583/204800000000000000) (10127382871975842929/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6132207/1048576) (6160913/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12005/2048) (14353/1048576) (by norm_num) hx6
  have hc6r : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9181284661/10000000000) := cos_encl2 _ (12005/2048) (isub (906845849/1000000000) (9181284661/10000000000) (imul_nn (9124444137/10000000000) (4562649507/5000000000) pt133.1 hd6.1 (by norm_num)) (imul_nx (-55985647/10000000000) (55985647/10000000000) pt133.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-123900279/312500000) := sin_encl2 _ (12005/2048) (iadd (-2107503941/5000000000) (-123900279/312500000) (imul_py (-409009999/1000000000) (-204485841/500000000) pt133.2 hd6.1 (by norm_num)) (imul_px (-31226973/2500000000) (31226973/2500000000) pt133.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (906845849/1000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9181284661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2107503941/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-123900279/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1521659041/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (198041583/625000000) := imul_nn (1521659041/5000000000) (198041583/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-145469287/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-266113027/2000000000) := imul_px (-145469287/1000000000) (-266113027/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1189881039/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (733780741/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (556013297/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (138345681/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (5493304350780511917/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13748341680619345311/512000000000000000) := imul_nn (5493304350780511917/204800000000000000) (13748341680619345311/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (442941/262144) (450755/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3491/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-74130667/625000000) := cos_encl2 _ (3491/2048) (isub (-740827663/5000000000) (-74130667/625000000) (imul_py (-1333947077/10000000000) (-1333798921/10000000000) pt134.1 hd7.1 (by norm_num)) (imul_px (-147708249/10000000000) (147708249/10000000000) pt134.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9930511087/10000000000) := sin_encl2 _ (3491/2048) (iadd (1236206001/1250000000) (9930511087/10000000000) (imul_nn (1981905837/2000000000) (991062991/1000000000) pt134.2 hd7.1 (by norm_num)) (imul_nx (-19881177/10000000000) (19881177/10000000000) pt134.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-740827663/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-74130667/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1236206001/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9930511087/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-116656909/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-362356533/10000000000) := imul_px (-116656909/2500000000) (-362356533/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (377667013/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3127482367/10000000000) := imul_nn (377667013/1250000000) (3127482367/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (956567221/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2572766431/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3577349401/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (846849563/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (5870263472159537523/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58767097409439025747/2048000000000000000) := imul_nn (5870263472159537523/204800000000000000) (58767097409439025747/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3702141/1048576) (3735171/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7263/2048) (16515/1048576) (by norm_num) hx8
  have hc8r : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-456433363/500000000) := cos_encl2 _ (7263/2048) (isub (-289183221/312500000) (-456433363/500000000) (imul_py (-9191835199/10000000000) (-9190695133/10000000000) pt135.1 hd8.1 (by norm_num)) (imul_nx (-62027873/10000000000) (62027873/10000000000) pt135.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1896517763/5000000000) := sin_encl2 _ (7263/2048) (iadd (-4083065543/10000000000) (-1896517763/5000000000) (imul_py (-3938294769/10000000000) (-39378063/100000000) pt135.2 hd8.1 (by norm_num)) (imul_nx (-72385387/5000000000) (72385387/5000000000) pt135.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-289183221/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-456433363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4083065543/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1896517763/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1346119411/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1285454547/5000000000) := imul_px (-1346119411/5000000000) (-1285454547/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1187891747/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-66764603/625000000) := imul_px (-1187891747/10000000000) (-66764603/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-38955219/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1857337/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1194728827/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3166014167/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (1550691245454376683/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62095763780124093971/2048000000000000000) := imul_nn (1550691245454376683/51200000000000000) (62095763780124093971/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1351141/262144) (1359899/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5295/1024) (4379/262144) (by norm_num) hx9
  have hc9r : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (457591209/1000000000) := cos_encl2 _ (5295/1024) (isub (855142113/2000000000) (457591209/1000000000) (imul_nn (2212751279/5000000000) (4426120097/10000000000) pt136.1 hd9.1 (by norm_num)) (imul_nx (-149791993/10000000000) (149791993/10000000000) pt136.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2222986191/2500000000) := sin_encl2 _ (5295/1024) (iadd (-4520534321/5000000000) (-2222986191/2500000000) (imul_py (-280222883/312500000) (-179317623/200000000) pt136.2 hd9.1 (by norm_num)) (imul_px (-36968193/5000000000) (36968193/5000000000) pt136.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (855142113/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (457591209/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4520534321/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2222986191/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1120770187/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1241356117/10000000000) := imul_nn (1120770187/10000000000) (1241356117/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1226333203/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-72837503/312500000) := imul_px (-1226333203/5000000000) (-72837503/312500000) hp9 hs9 (by norm_num)
  have hS9 : (341665807/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (621606727/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-3950547/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (835214071/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (650019771751954953/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32536678656564971409/1024000000000000000) := imul_nn (650019771751954953/20480000000000000) (32536678656564971409/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (169511/524288) (187865/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (349/1024) (9177/524288) (by norm_num) hx10
  have hc10r : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9483315903/10000000000) := cos_encl2 _ (349/1024) (isub (9364856001/10000000000) (9483315903/10000000000) (imul_nn (1177920507/1250000000) (1178100981/1250000000) pt137.1 hd10.1 (by norm_num)) (imul_px (-11701611/2000000000) (11701611/2000000000) pt137.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (701514541/2000000000) := sin_encl2 _ (349/1024) (iadd (635424381/2000000000) (701514541/2000000000) (imul_nn (3342091277/10000000000) (3342603333/10000000000) pt137.2 hd10.1 (by norm_num)) (imul_px (-41242343/2500000000) (41242343/2500000000) pt137.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9364856001/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9483315903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (635424381/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (701514541/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2302108959/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2416631723/10000000000) := imul_nn (2302108959/10000000000) (2416631723/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (12203339/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (178766827/2000000000) := imul_nn (12203339/156250000) (178766827/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1321887383/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3659845177/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (44862809/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (864524103/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (3384629177553578091/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67766918304579971643/2048000000000000000) := imul_nn (3384629177553578091/102400000000000000) (67766918304579971643/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (429153/262144) (438687/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (1695/1024) (4767/262144) (by norm_num) hx11
  have hc11r : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-331214523/5000000000) := cos_encl2 _ (1695/1024) (isub (-1024964839/10000000000) (-331214523/5000000000) (imul_py (-421883349/5000000000) (-843627187/10000000000) pt138.1 hd11.1 (by norm_num)) (imul_px (-181198141/10000000000) (181198141/10000000000) pt138.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9979682917/10000000000) := sin_encl2 _ (1695/1024) (iadd (621709261/625000000) (9979682917/10000000000) (imul_nn (9962691789/10000000000) (1245542413/1250000000) pt138.2 hd11.1 (by norm_num)) (imul_nx (-15343613/10000000000) (15343613/10000000000) pt138.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1024964839/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-331214523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621709261/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9979682917/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-246821149/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-19206597/1250000000) := imul_px (-246821149/10000000000) (-19206597/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1153661417/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1201600633/5000000000) := imul_nn (1153661417/5000000000) (1201600633/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2396953617/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3506192401/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1512563889/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (32283199/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (7014891472348878849/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70225946829683905073/2048000000000000000) := imul_nn (7014891472348878849/204800000000000000) (70225946829683905073/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1487127/524288) (1507049/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (731/256) (9961/524288) (by norm_num) hx12
  have hc12r : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2384524201/2500000000) := cos_encl2 _ (731/256) (isub (-9647072797/10000000000) (-2384524201/2500000000) (imul_py (-299795329/312500000) (-9591719073/10000000000) pt139.1 hd12.1 (by norm_num)) (imul_px (-53622269/10000000000) (53622269/10000000000) pt139.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3004625331/10000000000) := sin_encl2 _ (731/256) (iadd (1319791047/5000000000) (3004625331/10000000000) (imul_nn (1410924509/5000000000) (2822358407/10000000000) pt139.2 hd12.1 (by norm_num)) (imul_nx (-45566731/2500000000) (45566731/2500000000) pt139.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9647072797/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2384524201/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1319791047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3004625331/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-551533681/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2098144499/10000000000) := imul_px (-551533681/2500000000) (-2098144499/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (580642529/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (687110839/10000000000) := imul_nn (580642529/10000000000) (687110839/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (190818893/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (704023951/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3605770307/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4819360311/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (7240852036111270977/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7248803379124573423/204800000000000000) := imul_nn (7240852036111270977/204800000000000000) (7248803379124573423/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2065349/524288) (2085947/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2027/512) (10299/524288) (by norm_num) hx13
  have hc13r : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6696664547/10000000000) := cos_encl2 _ (2027/512) (isub (-6984533837/10000000000) (-6696664547/10000000000) (imul_py (-3420629583/5000000000) (-3419969609/5000000000) pt140.1 hd13.1 (by norm_num)) (imul_nx (-143274671/10000000000) (143274671/10000000000) pt140.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7157843773/10000000000) := sin_encl2 _ (2027/512) (iadd (-7428027433/10000000000) (-7157843773/10000000000) (imul_py (-3646819609/5000000000) (-1823057997/2500000000) pt140.2 hd13.1 (by norm_num)) (imul_nx (-26877643/2000000000) (26877643/2000000000) pt140.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6984533837/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6696664547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7428027433/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7157843773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1523119171/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1402972077/10000000000) := imul_px (-1523119171/10000000000) (-1402972077/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-809915969/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1499590561/10000000000) := imul_px (-809915969/5000000000) (-1499590561/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-666150139/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (203033/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1985938369/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (13279079/40000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp103 rp104 h1 h2
  have hx14r : (93125735518765317/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9322799899035258959/256000000000000000) := imul_nn (93125735518765317/2560000000000000) (9322799899035258959/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5202311/1048576) (5244537/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5101/1024) (21113/1048576) (by norm_num) hx14
  have hc14r : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (570464707/2000000000) := cos_encl2 _ (5101/1024) (isub (307946799/1250000000) (570464707/2000000000) (imul_nn (1328839771/5000000000) (531643677/2000000000) pt141.1 hd14.1 (by norm_num)) (imul_nx (-3882103/200000000) (3882103/200000000) pt141.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1198093069/1250000000) := sin_encl2 _ (5101/1024) (iadd (-4846872381/5000000000) (-1198093069/1250000000) (imul_py (-9640221731/10000000000) (-9638267583/10000000000) pt141.2 hd14.1 (by norm_num)) (imul_px (-53523031/10000000000) (53523031/10000000000) pt141.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (307946799/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (570464707/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4846872381/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1198093069/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (98667373/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (297615481/5000000000) := imul_nn (98667373/2000000000) (297615481/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-101145907/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1919368803/10000000000) := imul_px (-101145907/500000000) (-1919368803/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-838963413/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (600306787/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-36979771/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1400400947/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-243874633/10000000000) (340828887/10000000000) hM hS14 (by norm_num)
  have e2 := imul_px (-510295561/10000000000) (4831143941/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (690671611/1000000000) (2083308367/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1538136479/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (27998638119/10000000000) := iadd (1538136479/2500000000) (27998638119/10000000000) (iadd (-377085097/5000000000) (19665404651/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1157712159/1000000000) (1656764659/2000000000) hT hS14 (by norm_num)
  have f2 := imul_nx (-113782577/2000000000) (1877879/1250000000) hM hI14 (by norm_num)
  have f3 := icmul (-708021349/250000000) (-13435581621/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (763950931/500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (1858679507/500000000) := isub (763950931/500000000) (1858679507/500000000) (isub (-5796072311/5000000000) (442636809/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-241812579/10000000000) (-12044357/625000000) hM hr14 (by norm_num)
  have u2 := imul_px (-13957443739/5000000000) (-26456924467/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-28156700057/10000000000) (-26649634179/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6800243993/10000000000) (410689019/500000000) hT hr14 (by norm_num)
  have v2 := imul_nx (374876719/5000000000) (164362099/2000000000) hM hi14 (by norm_num)
  have hYI := isub (2989216749/5000000000) (3732013471/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1906686918737/10000000000) (-1902355432509/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12922668457/5000000000) (30186004639/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-14186488611/1250000000) (-46925103259/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1526595409/2500000000) (-4960673337/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-29899572631/2500000000) (-19762175971/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (318761437/2500000000) (1796764459/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (365132166937/10000000000) (192853577761/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-192216054887/5000000000) (-181667701239/5000000000) g3 g4 (by norm_num)
  have hPR2 : (9382734209/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (41488828149/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9258718781/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (16010831331/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9382734209/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9258718781/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (39/64) (28261/2048) (3501117/16777216) (9382734209/5000000000) (9258718781/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_G4x_c43
end EM

#print axioms EM.RB2_G4x_c43.tile0
#print axioms EM.RB2_G4x_c43.tile1
#print axioms EM.RB2_G4x_c43.tile2
#print axioms EM.RB2_G4x_c43.tile3
#print axioms EM.RB2_G4x_c43.tile4
#print axioms EM.RB2_G4x_c43.tile5
