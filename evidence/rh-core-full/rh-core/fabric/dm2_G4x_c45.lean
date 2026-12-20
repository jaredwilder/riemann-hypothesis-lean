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
namespace RB2_G4x_c45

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

theorem pt0 : ((-9861687433/10000000000) ≤ Real.cos (6775/2048) ∧ Real.cos (6775/2048) ≤ (-1232710929/1250000000)) ∧ ((-103590257/625000000) ≤ Real.sin (6775/2048) ∧ Real.sin (6775/2048) ≤ (-1657444111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 74 128 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (11298969/16777216) :=
  rpow_hi 2 (by norm_num) (73/128) 73 128 (11298969/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1749051989/2000000000) ≤ Real.cos (5397/2048) ∧ Real.cos (5397/2048) ≤ (-1093157493/1250000000)) ∧ ((4849786439/10000000000) ≤ Real.sin (5397/2048) ∧ Real.sin (5397/2048) ≤ (121244661/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 74 128 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4483135/8388608) :=
  rpow_hi 3 (by norm_num) (73/128) 73 128 (4483135/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9450634049/10000000000) ≤ Real.cos (341/1024) ∧ Real.cos (341/1024) ≤ (189012681/200000000)) ∧ ((1634435381/5000000000) ≤ Real.sin (341/1024) ∧ Real.sin (341/1024) ≤ (3268870763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 74 128 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (951191/2097152) :=
  rpow_hi 4 (by norm_num) (73/128) 73 128 (951191/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 74 128 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6700215/16777216) :=
  rpow_hi 5 (by norm_num) (73/128) 73 128 (6700215/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 74 128 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (6038523/16777216) :=
  rpow_hi 6 (by norm_num) (73/128) 73 128 (6038523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-275436461/1250000000) ≤ Real.cos (459/256) ∧ Real.cos (459/256) ≤ (-2203491687/10000000000)) ∧ ((9754210597/10000000000) ≤ Real.sin (459/256) ∧ Real.sin (459/256) ≤ (4877105299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 74 128 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2765159/8388608) :=
  rpow_hi 7 (by norm_num) (73/128) 73 128 (2765159/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-548778793/625000000) ≤ Real.cos (233/64) ∧ Real.cos (233/64) ≤ (-8780460687/10000000000)) ∧ ((-149555037/312500000) ≤ Real.sin (233/64) ∧ Real.sin (233/64) ≤ (-4785761183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 74 128 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1281199/4194304) :=
  rpow_hi 8 (by norm_num) (73/128) 73 128 (1281199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2647957149/5000000000) ≤ Real.cos (5397/1024) ∧ Real.cos (5397/1024) ≤ (5295914299/10000000000)) ∧ ((-4241264309/5000000000) ≤ Real.sin (5397/1024) ∧ Real.sin (5397/1024) ≤ (-8482528617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 74 128 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4791855/16777216) :=
  rpow_hi 9 (by norm_num) (73/128) 73 128 (4791855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1128095129/1250000000) ≤ Real.cos (57/128) ∧ Real.cos (57/128) ≤ (9024761033/10000000000)) ∧ ((4307399251/10000000000) ≤ Real.sin (57/128) ∧ Real.sin (57/128) ≤ (1076849813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 74 128 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (282025/1048576) :=
  rpow_hi 10 (by norm_num) (73/128) 73 128 (282025/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1921611151/10000000000) ≤ Real.cos (3613/2048) ∧ Real.cos (3613/2048) ≤ (-38432223/200000000)) ∧ ((9813633913/10000000000) ≤ Real.sin (3613/2048) ∧ Real.sin (3613/2048) ≤ (4906816957/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 74 128 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (4273669/16777216) :=
  rpow_hi 11 (by norm_num) (73/128) 73 128 (4273669/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-197003153/200000000) ≤ Real.cos (6079/2048) ∧ Real.cos (6079/2048) ≤ (-9850157649/10000000000)) ∧ ((172464323/1000000000) ≤ Real.sin (6079/2048) ∧ Real.sin (6079/2048) ≤ (1724643231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 74 128 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (2033385/8388608) :=
  rpow_hi 12 (by norm_num) (73/128) 73 128 (2033385/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5945496097/10000000000) ≤ Real.cos (8347/2048) ∧ Real.cos (8347/2048) ≤ (-185796753/312500000)) ∧ ((-8040589293/10000000000) ≤ Real.sin (8347/2048) ∧ Real.sin (8347/2048) ≤ (-2010147323/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 74 128 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1942649/8388608) :=
  rpow_hi 13 (by norm_num) (73/128) 73 128 (1942649/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3789720519/10000000000) ≤ Real.cos (10447/2048) ∧ Real.cos (10447/2048) ≤ (94743013/250000000)) ∧ ((-370163247/400000000) ≤ Real.sin (10447/2048) ∧ Real.sin (10447/2048) ≤ (-4627040587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 74 128 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3724509/16777216) :=
  rpow_hi 14 (by norm_num) (73/128) 73 128 (3724509/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9742285037/10000000000) ≤ Real.cos (6201/1024) ∧ Real.cos (6201/1024) ≤ (4871142519/5000000000)) ∧ ((-2255633449/10000000000) ≤ Real.sin (6201/1024) ∧ Real.sin (6201/1024) ≤ (-281954181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 74 128 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3580805/16777216) :=
  rpow_hi 15 (by norm_num) (73/128) 73 128 (3580805/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3932956367/5000000000) ≤ Real.cos (1363/2048) ∧ Real.cos (1363/2048) ≤ (1573182547/2000000000)) ∧ ((246989609/400000000) ≤ Real.sin (1363/2048) ∧ Real.sin (1363/2048) ≤ (3087370113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 74 128 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (1725701/8388608) :=
  rpow_hi 16 (by norm_num) (73/128) 73 128 (1725701/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((331765049/5000000000) ≤ Real.cos (3081/2048) ∧ Real.cos (3081/2048) ≤ (663530099/10000000000)) ∧ ((4988981053/5000000000) ≤ Real.sin (3081/2048) ∧ Real.sin (3081/2048) ≤ (9977962107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (37/64) 74 128 (815279/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((73/128):ℝ)) ≤ (3334109/16777216) :=
  rpow_hi 17 (by norm_num) (73/128) 73 128 (3334109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 76 128 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 75 128 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (73/128) 73 128 (2824741/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 72 128 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-4403061557/5000000000) ≤ Real.cos (5423/2048) ∧ Real.cos (5423/2048) ≤ (-8806123113/10000000000)) ∧ ((1184593699/2500000000) ≤ Real.sin (5423/2048) ∧ Real.sin (5423/2048) ≤ (4738374797/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (73/128) 73 128 (8966265/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 72 128 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((9398406403/10000000000) ≤ Real.cos (357/1024) ∧ Real.cos (357/1024) ≤ (2349601601/2500000000)) ∧ ((3416131887/10000000000) ≤ Real.sin (357/1024) ∧ Real.sin (357/1024) ≤ (213508243/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (73/128) 73 128 (7609523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 72 128 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-9561097607/10000000000) ≤ Real.cos (7043/2048) ∧ Real.cos (7043/2048) ≤ (-4780548803/5000000000)) ∧ ((-1465043733/5000000000) ≤ Real.sin (7043/2048) ∧ Real.sin (7043/2048) ≤ (-586017493/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (73/128) 73 128 (3350105/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 72 128 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((9494496941/10000000000) ≤ Real.cos (6107/1024) ∧ Real.cos (6107/1024) ≤ (4747248471/5000000000)) ∧ ((-1569596113/5000000000) ≤ Real.sin (6107/1024) ∧ Real.sin (6107/1024) ≤ (-125567689/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (73/128) 73 128 (3019259/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 72 128 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((-2422006181/10000000000) ≤ Real.cos (1859/1024) ∧ Real.cos (1859/1024) ≤ (-121100309/500000000)) ∧ ((606391369/625000000) ≤ Real.sin (1859/1024) ∧ Real.sin (1859/1024) ≤ (1940452381/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (73/128) 73 128 (5530313/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 72 128 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-8663455501/10000000000) ≤ Real.cos (7505/2048) ∧ Real.cos (7505/2048) ≤ (-17326911/20000000)) ∧ ((-4994450801/10000000000) ≤ Real.sin (7505/2048) ∧ Real.sin (7505/2048) ≤ (-12486127/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (73/128) 73 128 (5124791/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 72 128 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (73/128) 73 128 (2395925/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 72 128 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((4454031617/5000000000) ≤ Real.cos (483/1024) ∧ Real.cos (483/1024) ≤ (1781612647/2000000000)) ∧ ((4543832019/10000000000) ≤ Real.sin (483/1024) ∧ Real.sin (483/1024) ≤ (227191601/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (73/128) 73 128 (4512395/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 72 128 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-1094600467/5000000000) ≤ Real.cos (3669/2048) ∧ Real.cos (3669/2048) ≤ (-2189200933/10000000000)) ∧ ((4878713951/5000000000) ≤ Real.sin (3669/2048) ∧ Real.sin (3669/2048) ≤ (9757427903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (73/128) 73 128 (8347/32768) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 72 128 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (73/128) 73 128 (4066765/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 72 128 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((-2853707153/5000000000) ≤ Real.cos (8407/2048) ∧ Real.cos (8407/2048) ≤ (-1141482861/2000000000)) ∧ ((-8211298433/10000000000) ≤ Real.sin (8407/2048) ∧ Real.sin (8407/2048) ≤ (-64150769/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (73/128) 73 128 (3885293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 72 128 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (73/128) 73 128 (465563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 72 128 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-((73/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (73/128) 73 128 (27975/131072) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 72 128 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (73/128) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-55/128) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11298969/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6647533907/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-103119597/156250000) := imul_px (-6647533907/10000000000) (-103119597/156250000) hp2 hc2 (by norm_num)
  have hi2 : (-230356007/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-8598787/80000000) := imul_px (-230356007/2000000000) (-8598787/80000000) hp2 hs2 (by norm_num)
  have hS2 : (3352466093/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (53130403/156250000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-230356007/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-8598787/80000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4483135/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4695423671/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-115303397/250000000) := imul_px (-4695423671/10000000000) (-115303397/250000000) hp3 hc3 (by norm_num)
  have hi3 : (632717757/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2630976651/10000000000) := imul_nn (632717757/2500000000) (2630976651/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-671478789/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-151473761/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1379090993/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (389032069/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (951191/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (844874277/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4302300489/10000000000) := imul_nn (844874277/2000000000) (4302300489/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (56851223/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1528436123/10000000000) := imul_nn (56851223/400000000) (1528436123/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2881413807/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3090510401/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (175023223/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3084564399/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6700215/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1926446631/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-944459051/2500000000) := imul_px (-1926446631/5000000000) (-944459051/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-573110149/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1038803107/10000000000) := imul_px (-573110149/5000000000) (-1038803107/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-194295891/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-687325803/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (165415127/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (511440323/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6038523/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3329813059/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3409748709/10000000000) := imul_nn (3329813059/10000000000) (3409748709/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-311481439/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-142168513/1250000000) := imul_px (-311481439/2500000000) (-142168513/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (589583401/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1361211453/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (204112757/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (227103297/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2765159/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-387108891/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-334075783/5000000000) := imul_px (-387108891/5000000000) (-334075783/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3155789837/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (806530307/2500000000) := imul_nn (3155789837/10000000000) (806530307/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (792057911/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (102713567/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3564015351/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (258408401/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1281199/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-541078861/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1307805491/5000000000) := imul_px (-541078861/2000000000) (-1307805491/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-752307867/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-698032467/5000000000) := imul_px (-752307867/5000000000) (-698032467/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1121278483/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-280669821/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2059399617/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1369234741/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4791855/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (723402787/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (776567789/5000000000) := imul_nn (723402787/5000000000) (776567789/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-244805911/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1178153927/5000000000) := imul_px (-244805911/1000000000) (-1178153927/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (325527091/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (30993623/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-388659493/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (95540407/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (282025/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2363820969/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2447499673/10000000000) := imul_nn (2363820969/10000000000) (2447499673/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1096121913/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (300210141/2500000000) := imul_nn (1096121913/10000000000) (300210141/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (134467403/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3439295609/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (35373121/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (98937637/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4273669/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-534946847/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-21785911/500000000) := imul_px (-534946847/10000000000) (-21785911/500000000) hp11 hc11 (by norm_num)
  have hi11 : (2444293509/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (627183107/2500000000) := imul_nn (2444293509/10000000000) (627183107/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2154401213/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3003577389/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3151755929/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (204586731/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2033385/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1197792661/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-233356269/1000000000) := imul_px (-1197792661/5000000000) (-233356269/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (365557317/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (231651293/5000000000) := imul_nn (365557317/10000000000) (231651293/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-241184109/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (670014699/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1758656623/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2277518603/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1942649/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1413029209/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1313853543/10000000000) := imul_px (-1413029209/10000000000) (-1313853543/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-236099067/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-449639563/2500000000) := imul_px (-236099067/1250000000) (-449639563/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-827106659/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-160959711/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (162852071/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1378239477/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3724509/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (156731699/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (882467783/10000000000) := imul_nn (156731699/2000000000) (882467783/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2071242523/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1995547761/10000000000) := imul_px (-2071242523/10000000000) (-1995547761/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-870554823/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (238628939/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-442721813/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (760931193/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3580805/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2025631553/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2089253539/10000000000) := imul_nn (2025631553/10000000000) (2089253539/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-524323873/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-429246361/10000000000) := imul_px (-524323873/10000000000) (-429246361/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (115507673/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1163941239/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-483522843/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (10365151/312500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1725701/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (778456443/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (205622177/1250000000) := imul_nn (778456443/5000000000) (205622177/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (151169071/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (163051453/1250000000) := imul_nn (151169071/1250000000) (163051453/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (169499351/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1986429947/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121153441/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (204512057/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (815279/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3334109/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (20061275385919395537/512000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (777429/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3081/2048) (11307/524288) (by norm_num) hx17
  have hc17r : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (219679683/2500000000) := cos_encl2 _ (3081/2048) (isub (224093579/5000000000) (219679683/2500000000) (imul_nn (663375791/10000000000) (663530099/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-215188633/10000000000) (215188633/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992272057/10000000000) := sin_encl2 _ (3081/2048) (iadd (4980665867/5000000000) (9992272057/10000000000) (imul_nn (2493910421/2500000000) (9977962107/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-286199/200000000) (286199/200000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (219679683/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992272057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (87117571/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (174626353/10000000000) := imul_nn (87117571/10000000000) (174626353/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (48406509/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (397149613/2000000000) := imul_nn (48406509/250000000) (397149613/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2799107187/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4147486247/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1089283621/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3621844521/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1782122997/10000000000) (-9225573/78125000) hM hS17 (by norm_num)
  have e2 := imul_nn (30128691403/10000000000) (25071723523/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (1480998707/10000000000) (2968648001/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (29827567113/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (51931221703/10000000000) := iadd (29827567113/10000000000) (51931221703/10000000000) (iadd (14173284203/5000000000) (24481286851/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9677626081/2500000000) (14355203253/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-778130659/5000000000) (-183816611/2000000000) hM hI17 (by norm_num)
  have f3 := icmul (822910653/250000000) (6751543421/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2935935137/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (2606064821/1000000000) := isub (2935935137/5000000000) (2606064821/1000000000) (isub (39629587379/10000000000) (5897707433/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (73/128) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (9/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-37517381/5000000000) (-1470109/400000000) hM hr17 (by norm_num)
  have u2 := imul_nn (26777686609/10000000000) (13746069491/5000000000) hT hi17 (by norm_num)
  have hY := iadd (26702651847/10000000000) (27455386257/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (48192011/400000000) (604413527/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-426625561/5000000000) (-816859839/10000000000) hM hi17 (by norm_num)
  have hYI := isub (1010830057/5000000000) (327090523/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-124206543/500000000) (-2406005859/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479812166691/2500000000) (-957490779161/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (19447860717/10000000000) (10816192627/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16757569759/5000000000) (-16682854187/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (3765612179/10000000000) (1073911679/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-29749527339/10000000000) (-12387207471/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (84712519/5000000000) (75551691/2000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-381114432629/10000000000) (-7415805763/200000000) hw hi17 (by norm_num)
  have hZI := isub (92739928297/2500000000) (95373047771/2500000000) g3 g4 (by norm_num)
  have hPR2 : (15954042967/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (1540766967/400000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (48438781/80000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13459938957/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15954042967/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (48438781/80000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (73/128) (37/64) (14177/1024) (3334109/16777216) (15954042967/10000000000) (48438781/80000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-827855333/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3287913421/5000000000) := imul_px (-827855333/1250000000) (-3287913421/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1074883231/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-249515451/2500000000) := imul_px (-1074883231/10000000000) (-249515451/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (422144667/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1712086579/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1074883231/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-249515451/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-184502487/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-283077157/625000000) := imul_px (-184502487/400000000) (-283077157/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2585645389/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (429531/1600000) := imul_nn (2585645389/10000000000) (429531/1600000) hp3 hs3 (by norm_num)
  have hS3 : (-1235404839/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-552530677/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (755381079/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (843253473/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4209362203/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (428484181/1000000000) := imul_nn (4209362203/10000000000) (428484181/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (1317328863/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (711445831/5000000000) := imul_nn (1317328863/10000000000) (711445831/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (743489341/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (397472557/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2828091021/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (194337413/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-239314411/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-939187561/2500000000) := imul_px (-239314411/625000000) (-939187561/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-64970687/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-186721273/2000000000) := imul_px (-64970687/625000000) (-186721273/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-213768303/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-144242447/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1788560029/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2175792243/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3249033559/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3330137389/10000000000) := imul_nn (3249033559/10000000000) (3330137389/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-263912719/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-302848549/2500000000) := imul_px (-263912719/2000000000) (-302848549/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2393960347/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2753167601/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (234498217/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (964398047/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-669253283/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1416563/25000000) := imul_px (-669253283/10000000000) (-1416563/25000000) hp7 hc7 (by norm_num)
  have hi7 : (3128944737/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1597779889/5000000000) := imul_nn (3128944737/10000000000) (1597779889/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (215588383/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2186542401/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3597941171/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (166398313/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-135194921/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1308969053/5000000000) := imul_px (-135194921/500000000) (-1308969053/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1397464191/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-645762259/5000000000) := imul_px (-1397464191/10000000000) (-645762259/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-244797839/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-86279141/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (110023849/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2868433307/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (671509573/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (289498113/2000000000) := imul_nn (671509573/5000000000) (289498113/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2453025959/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1182410553/5000000000) := imul_px (-2453025959/10000000000) (-1182410553/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (36382779/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (50804743/500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-252548979/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (503612201/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (29502873/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2440615117/10000000000) := imul_nn (29502873/125000000) (2440615117/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (248416813/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1097226303/10000000000) := imul_nn (248416813/2500000000) (1097226303/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (272405763/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3456709977/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (741118273/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (200104813/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-436763889/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-339675629/10000000000) := imul_px (-436763889/10000000000) (-339675629/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (48318111/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (154773263/625000000) := imul_nn (48318111/200000000) (154773263/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2287293741/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (779258587/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3157023823/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (509651339/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1167065813/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-45406443/200000000) := imul_px (-1167065813/5000000000) (-45406443/200000000) hp12 hc12 (by norm_num)
  have hi12 : (222420449/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2709217/50000000) := imul_nn (222420449/5000000000) (2709217/50000000) hp12 hs12 (by norm_num)
  have hS12 : (-9367577/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (423356099/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3601864721/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (144345441/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1454611783/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-27144757/200000000) := imul_px (-1454611783/10000000000) (-27144757/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-1798926031/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-854094073/5000000000) := imul_px (-1798926031/10000000000) (-854094073/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-375362417/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-127631413/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (180293869/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1455432983/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (687323413/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (196014813/2500000000) := imul_nn (687323413/10000000000) (196014813/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2058792933/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-993539181/5000000000) := imul_px (-2058792933/10000000000) (-993539181/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-162825251/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (341917/12500000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-255854243/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (230946901/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1960938891/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (506551171/2500000000) := imul_nn (1960938891/10000000000) (506551171/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-596042823/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-100391777/2000000000) := imul_px (-596042823/10000000000) (-100391777/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (286703159/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (574934571/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-425948533/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (421828719/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-970202089/10000000000) (-474852107/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-2945346753/2500000000) (5833718169/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (5882816673/2000000000) (1519653513/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (2082811783/1250000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (17875968161/5000000000) := iadd (2082811783/1250000000) (17875968161/5000000000) (iadd (-12751589101/10000000000) (2679433031/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15842589403/10000000000) (993888663/312500000) hT hS15 (by norm_num)
  have f2 := imul_nx (-177958991/10000000000) (14375763/400000000) hM hI15 (by norm_num)
  have f3 := icmul (-1788128469/2000000000) (-301175331/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23012578603/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5115379819/1250000000) := isub (23012578603/10000000000) (5115379819/1250000000) (isub (241924927/156250000) (31982396207/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-427402551/5000000000) (-811951259/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-2060756943/2500000000) (-6934287487/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-4548916437/5000000000) (-3873119373/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2708929839/1000000000) (700539493/250000000) hT hr15 (by norm_num)
  have v2 := imul_nx (4156847/200000000) (125727783/5000000000) hM hi15 (by norm_num)
  have hYI := isub (3354730353/1250000000) (2781373737/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1915047476293/10000000000) (-119424059391/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (21585083007/10000000000) (2971200943/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-77605563331/2000000000) (-374693252129/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1416770399/10000000000) (-1083482419/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-194722293527/5000000000) (-93944183637/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4232702873/10000000000) (963241803/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (9591354831/1000000000) (22829006079/2000000000) hw hi15 (by norm_num)
  have hZI := isub (-54956163761/5000000000) (-18219467859/2000000000) g3 g4 (by norm_num)
  have hPR2 : (18372032597/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (19106602117/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2123771469/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (26998020811/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18372032597/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2123771469/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (37/64) (75/128) (28323/2048) (3505843/16777216) (18372032597/10000000000) (2123771469/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-658707573/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6540313353/10000000000) := imul_px (-658707573/1000000000) (-6540313353/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-26726957/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-992671659/10000000000) := imul_px (-26726957/250000000) (-992671659/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (341292427/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3459686647/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-26726957/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-992671659/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4573142637/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-140328967/312500000) := imul_px (-4573142637/10000000000) (-140328967/312500000) hp3 hc3 (by norm_num)
  have hi3 : (2563548047/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2661626087/10000000000) := imul_nn (2563548047/10000000000) (2661626087/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1160218367/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1030840297/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1494469767/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (417238607/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4164019141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4238685411/10000000000) := imul_nn (4164019141/10000000000) (4238685411/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (260627731/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (703782123/5000000000) := imul_nn (260627731/2000000000) (703782123/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1501900387/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1603922557/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1398804211/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1538259337/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp96 rp97 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-472648291/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-148392387/400000000) := imul_px (-472648291/1250000000) (-148392387/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-513270957/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-921940959/10000000000) := imul_px (-513270957/5000000000) (-921940959/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-388692777/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-501964561/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (442766627/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (430915543/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3203870389/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (820961659/2500000000) := imul_nn (3203870389/10000000000) (820961659/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-130122093/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1194555219/10000000000) := imul_px (-130122093/1000000000) (-1194555219/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (485296967/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (111275283/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (234922789/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30000703/312500000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-6591559/100000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-55807633/1000000000) := imul_px (-6591559/100000000) (-55807633/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3081737271/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3147346653/10000000000) := imul_nn (3081737271/10000000000) (3147346653/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (353465787/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (444761149/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3551582849/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4107369149/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1330163423/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1287875757/5000000000) := imul_px (-1330163423/5000000000) (-1287875757/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-4296703/31250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1270712331/10000000000) := imul_px (-4296703/31250000) (-1270712331/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-892997911/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-351945769/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2176637889/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1418328409/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp104 rp105 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (82510111/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1422855297/10000000000) := imul_nn (82510111/625000000) (1422855297/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-602819297/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2324573287/10000000000) := imul_px (-602819297/2500000000) (-2324573287/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (85432773/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (133863691/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-234639299/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (512083531/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp106 rp107 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (579537797/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2397103753/10000000000) := imul_nn (579537797/2500000000) (2397103753/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (60996997/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (538832459/5000000000) := imul_nn (60996997/625000000) (538832459/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2745315053/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3468013281/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (741312653/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1589748449/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-107164497/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-83342881/2500000000) := imul_px (-107164497/2500000000) (-83342881/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2371068299/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (486082643/2000000000) := imul_nn (2371068299/10000000000) (486082643/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (463331413/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3134641757/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (389047619/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (31407513/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1144627653/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2226672957/10000000000) := imul_px (-1144627653/5000000000) (-2226672957/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (436288391/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (66428231/1250000000) := imul_nn (436288391/10000000000) (66428231/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (27401759/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1134961/12500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3548669343/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (568948439/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1425753441/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1330311333/10000000000) := imul_px (-1425753441/10000000000) (-1330311333/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1763236767/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-334859811/2000000000) := imul_px (-1763236767/10000000000) (-334859811/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-699175841/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-422342533/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3487173/19531250) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2877288457/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (21040547/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (768059179/10000000000) := imul_nn (21040547/312500000) (768059179/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2016779733/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1946528919/10000000000) := imul_px (-2016779733/10000000000) (-1946528919/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-362527089/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (172858323/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-231347157/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (465379769/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp116 rp117 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1919887913/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1983787143/10000000000) := imul_nn (1919887913/10000000000) (1983787143/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-36472811/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-245725351/5000000000) := imul_px (-36472811/625000000) (-245725351/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (238966747/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2329503789/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-814912133/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (109827209/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-964560163/10000000000) (-121350301/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11269900559/10000000000) (6075461017/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (5759663739/2000000000) (5951361429/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (16563857973/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (17673433479/5000000000) := iadd (16563857973/10000000000) (17673433479/5000000000) (iadd (-6117230361/5000000000) (5590059813/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (515811707/312500000) (16108040971/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-36380263/2000000000) (84356139/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-109418433/125000000) (-737176053/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (11770155299/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (41151457897/10000000000) := isub (11770155299/5000000000) (41151457897/10000000000) (isub (4042137517/2500000000) (32397983257/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-102676483/1250000000) (-24373577/312500000) hM hr15 (by norm_num)
  have u2 := imul_px (-4035232133/5000000000) (-3394561343/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-889187613/1000000000) (-151381543/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (26522201579/10000000000) (1097398501/400000000) hT hr15 (by norm_num)
  have v2 := imul_nx (199651847/10000000000) (241632373/10000000000) hM hi15 (by norm_num)
  have hYI := isub (13140284603/5000000000) (13617655339/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957517024279/5000000000) (-1910771522521/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5935897827/2500000000) (12965240479/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-189950996197/5000000000) (-366846715059/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-30264241/200000000) (-1166880461/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-95353801111/2500000000) (-575021243/15625000) g1 g2 (by norm_num)
  have g3 := imul_nn (1139625849/2500000000) (2572027737/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (9390500061/1000000000) (111754679859/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-107196176463/10000000000) (-5547559071/625000000) g3 g4 (by norm_num)
  have hPR2 : (18229423189/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (4718535631/1250000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1865424189/2000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27518056933/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18229423189/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1865424189/2000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (75/128) (19/32) (28323/2048) (1716225/8388608) (18229423189/10000000000) (1865424189/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-82645417/125000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6564012489/10000000000) := imul_px (-82645417/125000000) (-6564012489/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1145559753/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-106904361/1000000000) := imul_px (-1145559753/10000000000) (-106904361/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (42354583/125000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3435987511/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1145559753/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-106904361/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4655295399/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1143179991/2500000000) := imul_px (-4655295399/10000000000) (-1143179991/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2509241873/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2608491663/10000000000) := imul_nn (2509241873/10000000000) (2608491663/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1266928759/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1136732453/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (34092053/250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1539448053/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (835773269/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (851191203/2000000000) := imul_nn (835773269/2000000000) (851191203/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1405970503/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (23624559/156250000) := imul_nn (1405970503/10000000000) (23624559/156250000) hp4 hs4 (by norm_num)
  have hS4 : (1455968793/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1559611781/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2769652623/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3051419829/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-951187867/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3730631601/10000000000) := imul_px (-951187867/2500000000) (-3730631601/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1131898307/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-512911557/5000000000) := imul_px (-1131898307/10000000000) (-512911557/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-446406941/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-611408039/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (409438579/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (405119343/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (131341071/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (840587661/2500000000) := imul_nn (131341071/400000000) (840587661/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1228606453/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1121538323/10000000000) := imul_px (-1228606453/10000000000) (-1121538323/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2390712893/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (550188521/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (409147863/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (113007299/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-381268433/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-164517699/2500000000) := imul_px (-381268433/5000000000) (-164517699/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (31081767/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3177447517/10000000000) := imul_nn (31081767/100000000) (3177447517/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1628176027/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2092871809/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3517324563/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4081505909/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-532359701/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1286731031/5000000000) := imul_px (-532359701/2000000000) (-1286731031/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-740184879/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-343392057/2500000000) := imul_px (-740184879/5000000000) (-343392057/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-516811239/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-480590253/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (407390961/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2707937681/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1422181937/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1526702303/10000000000) := imul_nn (1422181937/10000000000) (1526702303/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1203197433/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-463241023/2000000000) := imul_px (-1203197433/5000000000) (-463241023/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (388559459/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (20922241/200000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-369440061/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (195866283/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1160839323/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (480773137/2000000000) := imul_nn (1160839323/5000000000) (480773137/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (215316039/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (294857999/2500000000) := imul_nn (215316039/2000000000) (294857999/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (542047621/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (689995547/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (353570067/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (785582281/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-262509323/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-85526343/2000000000) := imul_px (-262509323/5000000000) (-85526343/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (239892981/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2462172289/10000000000) := imul_nn (239892981/1000000000) (2462172289/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2185219459/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (151117301/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (388258743/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4033336851/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1174763817/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-572174313/2500000000) := imul_px (-1174763817/5000000000) (-572174313/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (71705811/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (454395099/10000000000) := imul_nn (71705811/2000000000) (454395099/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-6572327/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5731631/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3464598999/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (89754639/200000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-692497957/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1287787699/10000000000) := imul_px (-692497957/5000000000) (-1287787699/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-925660251/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-881438119/5000000000) := imul_px (-925660251/5000000000) (-881438119/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1549304089/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-554138931/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1613278497/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (85151741/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (383833289/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (864459749/10000000000) := imul_nn (383833289/5000000000) (864459749/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2028975819/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-488706283/2500000000) := imul_px (-2028975819/10000000000) (-488706283/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-781637511/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (155160409/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-207848661/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (38501529/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1983225949/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2045516273/10000000000) := imul_nn (1983225949/10000000000) (2045516273/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-128336867/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-420260299/10000000000) := imul_px (-128336867/2500000000) (-420260299/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (600794219/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2355837091/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-92904479/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (349770281/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1523551267/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (804864573/5000000000) := imul_nn (1523551267/10000000000) (804864573/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1183438491/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (638230467/5000000000) := imul_nn (1183438491/10000000000) (638230467/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (545027941/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3965566237/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (254393701/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (325246243/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp120 rp121 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (20061275385919395537/512000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (777429/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3081/2048) (11307/524288) (by norm_num) hx17
  have hc17r : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (219679683/2500000000) := cos_encl2 _ (3081/2048) (isub (224093579/5000000000) (219679683/2500000000) (imul_nn (663375791/10000000000) (663530099/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-215188633/10000000000) (215188633/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992272057/10000000000) := sin_encl2 _ (3081/2048) (iadd (4980665867/5000000000) (9992272057/10000000000) (imul_nn (2493910421/2500000000) (9977962107/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-286199/200000000) (286199/200000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (219679683/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992272057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (10651307/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (85401777/5000000000) := imul_nn (10651307/1250000000) (85401777/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (236734143/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (971138723/5000000000) := imul_nn (236734143/1250000000) (971138723/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2810350161/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4136369791/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (429653369/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3568508661/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-872515503/5000000000) (-1163660613/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29709649341/10000000000) (6175628331/1250000000) hT hI17 (by norm_num)
  have e3 := icmul (181072219/1250000000) (1451830209/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (29413196087/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (51145026453/10000000000) := iadd (29413196087/10000000000) (51145026453/10000000000) (iadd (5592923667/2000000000) (9648273207/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38865990043/10000000000) (28633454359/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-94091537/625000000) (-44475837/500000000) hM hI17 (by norm_num)
  have f3 := icmul (4024480431/1250000000) (16509358291/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (6736790201/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (13288264931/5000000000) := isub (6736790201/10000000000) (13288264931/5000000000) (isub (39755506783/10000000000) (5877237331/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-288231/40000000) (-17641227/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (26191488797/10000000000) (26890300149/10000000000) hT hi17 (by norm_num)
  have hY := iadd (26119431047/10000000000) (5371003539/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (147303207/1250000000) (1182364251/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-409699149/5000000000) (-98022731/1250000000) hM hi17 (by norm_num)
  have hYI := isub (122662969/625000000) (7960317/25000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1919236459733/10000000000) (-1914969351291/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2160873413/1000000000) (1189781189/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-32781240829/10000000000) (-4079385291/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1023105031/2500000000) (4621770339/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-5737764141/2000000000) (-467830833/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (11508063/625000000) (25402357/625000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-372768968929/10000000000) (-362670902599/10000000000) hw hi17 (by norm_num)
  have hZI := isub (362855031607/10000000000) (373175406641/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3961263941/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (38027978721/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (216357123/312500000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (685612933/250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3961263941/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (216357123/312500000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (37/64) (75/128) (14177/1024) (3261121/16777216) (3961263941/2500000000) (216357123/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp90 rp91 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3287963481/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1305712561/2000000000) := imul_px (-3287963481/5000000000) (-1305712561/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-113937311/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-26581753/250000000) := imul_px (-113937311/1000000000) (-26581753/250000000) hp2 hs2 (by norm_num)
  have hS2 : (1712036519/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (694287439/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-113937311/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-26581753/250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp92 rp93 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2307755329/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4533640763/10000000000) := imul_px (-2307755329/5000000000) (-4533640763/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (155487343/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (646549791/2500000000) := imul_nn (155487343/625000000) (646549791/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-59571881/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-66387723/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (674212189/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (380732261/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp94 rp95 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4133851783/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (168404431/400000000) := imul_nn (4133851783/10000000000) (168404431/400000000) hp4 hc4 (by norm_num)
  have hi4 : (1390825451/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1495684787/10000000000) := imul_nn (1390825451/10000000000) (1495684787/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2942414163/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3147907207/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2739249829/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3018613831/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp96 rp97 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3757210591/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-460502173/1250000000) := imul_px (-3757210591/10000000000) (-460502173/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1117755087/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1013005461/10000000000) := imul_px (-1117755087/10000000000) (-1013005461/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-203699107/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-536110177/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (810747371/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (200560837/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp98 rp99 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3237884133/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3315612109/10000000000) := imul_nn (3237884133/10000000000) (3315612109/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1211528143/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1105948387/10000000000) := imul_px (-1211528143/10000000000) (-1105948387/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (484617541/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (694875483/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (409966599/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (899659983/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp100 rp101 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-751032063/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-129628451/2000000000) := imul_px (-751032063/10000000000) (-129628451/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (382660321/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1564753831/5000000000) := imul_nn (382660321/1250000000) (1564753831/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (836027821/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2131359677/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3471249167/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (805833529/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp102 rp103 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-523781069/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-158249511/625000000) := imul_px (-523781069/2000000000) (-158249511/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-1456514557/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1351433953/10000000000) := imul_px (-1456514557/10000000000) (-1351433953/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-946849703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-400632499/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (201473461/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (669433423/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp104 rp105 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (279595453/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1500718907/10000000000) := imul_nn (279595453/2000000000) (1500718907/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2365439723/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-227678471/1000000000) := imul_px (-2365439723/10000000000) (-227678471/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (225563781/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (137510801/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-350705113/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (200474491/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp106 rp107 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (570071823/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2361009491/10000000000) := imul_nn (570071823/2500000000) (2361009491/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1057386707/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (231681009/2000000000) := imul_nn (1057386707/10000000000) (231681009/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1365707427/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3461095899/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (353340797/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1559354027/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp108 rp109 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-20610993/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-419695217/10000000000) := imul_px (-20610993/400000000) (-419695217/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (470881523/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (75514901/312500000) := imul_nn (470881523/2000000000) (75514901/312500000) hp11 hs11 (by norm_num)
  have hS11 : (2216140029/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1520700341/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3061089209/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3975830859/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp110 rp111 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-576088827/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-112234739/500000000) := imul_px (-576088827/2500000000) (-112234739/500000000) hp12 hc12 (by norm_num)
  have hi12 : (175817989/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (445658839/10000000000) := imul_nn (175817989/5000000000) (445658839/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-88215279/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (398352951/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3412725187/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2210744849/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp112 rp113 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-169689837/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1262239017/10000000000) := imul_px (-169689837/1250000000) (-1262239017/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-907295887/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-863951089/5000000000) := imul_px (-907295887/5000000000) (-863951089/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-57829359/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-93106623/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1598133413/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (8417461/31250000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (37600057/500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (423409483/5000000000) := imul_nn (37600057/500000000) (423409483/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1987571089/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1914933867/10000000000) := imul_px (-1987571089/10000000000) (-1914933867/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-138746567/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (381285851/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-97359419/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (778653653/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp116 rp117 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (970854203/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2002694453/10000000000) := imul_nn (970854203/5000000000) (2002694453/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-251300403/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-411462423/10000000000) := imul_px (-251300403/5000000000) (-411462423/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1247975571/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (148998769/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-446019241/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (36719123/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp122 rp123 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1490904619/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (393808957/2500000000) := imul_nn (1490904619/10000000000) (393808957/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (579039889/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (39034653/312500000) := imul_nn (579039889/5000000000) (39034653/312500000) hp16 hs16 (by norm_num)
  have hS16 : (273888019/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (989804033/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (16627581/625000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (808150063/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-163936293/1000000000) (-1112670077/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (735848401/2000000000) (2797154161/1250000000) hT hI16 (by norm_num)
  have e3 := icmul (1490904619/625000000) (393808957/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (25894352979/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (46468336459/10000000000) := iadd (25894352979/10000000000) (46468336459/10000000000) (iadd (81595163/400000000) (21264563211/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18938794829/5000000000) (219257059/40000000) hT hS16 (by norm_num)
  have f2 := imul_py (-669249271/10000000000) (-27019819/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (579039889/312500000) (39034653/19531250) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (8999963299/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (36954237573/10000000000) := isub (8999963299/5000000000) (36954237573/10000000000) (isub (18992834467/5000000000) (55483514021/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-326123043/5000000000) (-605680001/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1000985521/625000000) (2161696389/1250000000) hT hi16 (by norm_num)
  have hY := iadd (61454089/40000000) (16687891111/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1288662461/625000000) (21808709311/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-517209153/10000000000) (-470469909/10000000000) hM hi16 (by norm_num)
  have hYI := isub (4217813857/2000000000) (87210619/39062500) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959611515999/5000000000) (-478738980889/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (23769607543/10000000000) (5191772461/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-302322888193/10000000000) (-285501663161/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1376355091/5000000000) (405318073/1250000000) hwi hi16 (by norm_num)
  have hZ := iadd (-299570178011/10000000000) (-282259118577/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (3543821767/10000000000) (1022283249/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-59932964067/2500000000) (-221767173083/10000000000) hw hi16 (by norm_num)
  have hZI := isub (4506219897/200000000) (15238811829/625000000) g3 g4 (by norm_num)
  have hPR2 : (15990146079/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (37316475759/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (801046213/1000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (27679603917/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15990146079/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (801046213/1000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (75/128) (19/32) (14177/1024) (1652537/8388608) (15990146079/10000000000) (801046213/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (73/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (56739/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (56739/4096) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-55/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2824741/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp125 rp126 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19664238938920580163/2048000000000000000) := imul_nn (4913373789392570739/512000000000000000) (19664238938920580163/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3474191/1048576) (3479793/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2801/1048576) (by norm_num) hx2
  have hc2r : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9843769589/10000000000) := cos_encl2 _ (6791/2048) (isub (-9853070931/10000000000) (-9843769589/10000000000) (imul_py (-9848437829/10000000000) (-9848402691/10000000000) pt124.1 hd2.1 (by norm_num)) (imul_nx (-2316551/5000000000) (2316551/5000000000) pt124.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1708123431/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1760744739/10000000000) (-1708123431/10000000000) (imul_py (-86721859/500000000) (-173443099/1000000000) pt124.2 hd2.1 (by norm_num)) (imul_nx (-26307559/10000000000) (26307559/10000000000) pt124.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853070931/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9843769589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1760744739/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1708123431/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3335894603/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1325898149/2000000000) := imul_px (-3335894603/5000000000) (-1325898149/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-149031173/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1150371143/10000000000) := imul_px (-149031173/1250000000) (-1150371143/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1664105397/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (674101851/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-149031173/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1150371143/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8966265/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp128 rp129 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62334162646790334261/4096000000000000000) := imul_nn (7787513208217291253/512000000000000000) (62334162646790334261/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1386015/524288) (1390561/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5423/2048) (2273/524288) (by norm_num) hx3
  have hc3r : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8785497587/10000000000) := cos_encl2 _ (5423/2048) (isub (-8826665881/10000000000) (-8785497587/10000000000) (imul_py (-4403061557/5000000000) (-4403020177/5000000000) pt127.1 hd3.1 (by norm_num)) (imul_px (-20542767/10000000000) (20542767/10000000000) pt127.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2388276447/5000000000) := sin_encl2 _ (5423/2048) (iadd (587519021/1250000000) (2388276447/5000000000) (imul_nn (947666053/2000000000) (4738374797/10000000000) pt127.2 hd3.1 (by norm_num)) (imul_nx (-38178097/10000000000) (38178097/10000000000) pt127.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8826665881/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8785497587/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (587519021/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2388276447/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-594738609/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2347621307/5000000000) := imul_px (-594738609/1250000000) (-2347621307/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (627976803/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (321842977/1250000000) := imul_nn (627976803/2500000000) (321842977/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-714849039/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1324733359/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (329914457/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1424372673/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7609523/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp131 rp132 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3932847787781596821/204800000000000000) := imul_nn (9826747578791733783/512000000000000000) (3932847787781596821/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23197/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (357/1024) (349/65536) (by norm_num) hx4
  have hc4r : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9416598391/10000000000) := cos_encl2 _ (357/1024) (isub (9380081151/10000000000) (9416598391/10000000000) (imul_nn (4699136569/5000000000) (2349601601/2500000000) pt130.1 hd4.1 (by norm_num)) (imul_px (-18191987/10000000000) (18191987/10000000000) pt130.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (693236277/2000000000) := sin_encl2 _ (357/1024) (iadd (67320679/200000000) (693236277/2000000000) (imul_nn (3416083447/10000000000) (213508243/625000000) pt130.2 hd4.1 (by norm_num)) (imul_px (-50049497/10000000000) (50049497/10000000000) pt130.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9380081151/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9416598391/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (67320679/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (693236277/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (531807119/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4317530829/10000000000) := imul_nn (531807119/1250000000) (4317530829/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1526708171/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1589251699/10000000000) := imul_nn (1526708171/10000000000) (1589251699/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1412379437/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (299279747/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2846365999/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (753406093/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3350105/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp134 rp135 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9131789771364889761/409600000000000000) := imul_nn (22817001284565008559/1024000000000000000) (9131789771364889761/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599415/1048576) (3612617/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7043/2048) (6601/1048576) (by norm_num) hx5
  have hc5r : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1908492531/2000000000) := cos_encl2 _ (7043/2048) (isub (-4789771553/5000000000) (-1908492531/2000000000) (imul_py (-9561097607/10000000000) (-4780454077/5000000000) pt133.1 hd5.1 (by norm_num)) (imul_nx (-18445499/10000000000) (18445499/10000000000) pt133.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869840343/10000000000) := sin_encl2 _ (7043/2048) (iadd (-186892283/625000000) (-2869840343/10000000000) (imul_py (-1465043733/5000000000) (-586005881/2000000000) pt133.2 hd5.1 (by norm_num)) (imul_nx (-30094531/5000000000) (30094531/5000000000) pt133.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4789771553/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1908492531/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-186892283/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869840343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3874131019/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3810912591/10000000000) := imul_px (-3874131019/10000000000) (-3810912591/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-241863791/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-286527469/2500000000) := imul_px (-241863791/2000000000) (-286527469/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-209874429/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-818115121/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (409261761/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (14589957/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3019259/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp137 rp138 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20332528104916222071/819200000000000000) := imul_nn (25401773995232894417/1024000000000000000) (20332528104916222071/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3123111/524288) (3130457/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6107/1024) (3673/524288) (by norm_num) hx6
  have hc6r : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1903297831/2000000000) := cos_encl2 _ (6107/1024) (isub (4736135867/5000000000) (1903297831/2000000000) (imul_nn (9494263947/10000000000) (4747248471/5000000000) pt136.1 hd6.1 (by norm_num)) (imul_nx (-21992213/10000000000) (21992213/10000000000) pt136.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-384074959/1250000000) := sin_encl2 _ (6107/1024) (iadd (-3205707743/10000000000) (-384074959/1250000000) (imul_py (-1569596113/5000000000) (-3139115189/10000000000) pt136.2 hd6.1 (by norm_num)) (imul_px (-66515517/10000000000) (66515517/10000000000) pt136.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4736135867/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1903297831/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3205707743/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-384074959/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1704647641/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3473496511/10000000000) := imul_nn (1704647641/5000000000) (3473496511/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-234015181/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-221180301/2000000000) := imul_px (-234015181/2000000000) (-221180301/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2359923137/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (265538139/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (466971139/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (761612991/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5530313/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp140 rp141 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27602248986824989689/1024000000000000000) := imul_nn (27587168183143931083/1024000000000000000) (27602248986824989689/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (477891/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (1859/1024) (1987/262144) (by norm_num) hx7
  have hc7r : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-587098841/2500000000) := cos_encl2 _ (1859/1024) (isub (-124777371/500000000) (-587098841/2500000000) (imul_py (-2422006181/10000000000) (-2421936603/10000000000) pt139.1 hd7.1 (by norm_num)) (imul_px (-73541239/10000000000) (73541239/10000000000) pt139.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430155059/2500000000) := sin_encl2 _ (1859/1024) (iadd (4841812429/5000000000) (2430155059/2500000000) (imul_nn (9701983189/10000000000) (1940452381/2000000000) pt139.2 hd7.1 (by norm_num)) (imul_nx (-18358331/10000000000) (18358331/10000000000) pt139.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-124777371/500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-587098841/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4841812429/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2430155059/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-417607609/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-774107063/10000000000) := imul_px (-417607609/5000000000) (-774107063/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3192035939/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1626659121/5000000000) := imul_nn (3192035939/10000000000) (1626659121/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1524707919/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1881274327/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1829503539/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4014931233/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5124791/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp143 rp144 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117985433633422769253/4096000000000000000) := imul_nn (29480242736381779477/1024000000000000000) (117985433633422769253/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60171/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7505/2048) (131/16384) (by norm_num) hx8
  have hc8r : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4311622457/5000000000) := cos_encl2 _ (7505/2048) (isub (-217584729/250000000) (-4311622457/5000000000) (imul_py (-8663455501/10000000000) (-8663178573/10000000000) pt142.1 hd8.1 (by norm_num)) (imul_nx (-39933659/10000000000) (39933659/10000000000) pt142.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-246251079/500000000) := sin_encl2 _ (7505/2048) (iadd (-2531860187/5000000000) (-246251079/500000000) (imul_py (-4994450801/10000000000) (-4994291153/10000000000) pt142.2 hd8.1 (by norm_num)) (imul_nx (-69269573/10000000000) (69269573/10000000000) pt142.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-217584729/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4311622457/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2531860187/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-246251079/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1351047207/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2634068007/10000000000) := imul_px (-1351047207/5000000000) (-2634068007/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-62884241/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-752201863/5000000000) := imul_px (-62884241/400000000) (-752201863/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-235477299/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-9409921/125000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2086901053/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2510527507/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2395925/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp146 rp147 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124668325293530341029/4096000000000000000) := imul_nn (7787513208220580317/256000000000000000) (124668325293530341029/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1385943/262144) (1390377/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (2217/262144) (by norm_num) hx9
  have hc9r : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115217233/2000000000) := cos_encl2 _ (10845/2048) (isub (13586719/25000000) (1115217233/2000000000) (imul_nn (2752644219/5000000000) (5505485327/10000000000) pt145.1 hd9.1 (by norm_num)) (imul_nx (-35300419/5000000000) (35300419/5000000000) pt145.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4150586069/5000000000) := sin_encl2 _ (10845/2048) (iadd (-4197296243/5000000000) (-4150586069/5000000000) (imul_py (-260875987/312500000) (-104346663/125000000) pt145.2 hd9.1 (by norm_num)) (imul_px (-23280451/5000000000) (23280451/5000000000) pt145.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (13586719/25000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1115217233/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4197296243/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4150586069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1552236543/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (405049651/2500000000) := imul_nn (1552236543/10000000000) (405049651/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-487829873/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2370951873/10000000000) := imul_px (-487829873/2000000000) (-2370951873/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (732129/19531250) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (216851231/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-44031039/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (69787817/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4512395/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp149 rp150 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65323187795719893591/2048000000000000000) := imul_nn (3264374886336332047/102400000000000000) (65323187795719893591/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (60651/131072) (62997/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (483/1024) (1173/131072) (by norm_num) hx10
  have hc10r : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (447436363/500000000) := cos_encl2 _ (483/1024) (isub (8867042487/10000000000) (447436363/500000000) (imul_nn (556731657/625000000) (1781612647/2000000000) pt148.1 hd10.1 (by norm_num)) (imul_px (-1626561/400000000) (1626561/400000000) pt148.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4623552771/10000000000) := sin_encl2 _ (483/1024) (iadd (4463929311/10000000000) (4623552771/10000000000) (imul_nn (2271825031/5000000000) (227191601/500000000) pt148.2 hd10.1 (by norm_num)) (imul_px (-79720751/10000000000) (79720751/10000000000) pt148.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8867042487/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (447436363/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4463929311/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4623552771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (298109637/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2450538233/10000000000) := imul_nn (298109637/1250000000) (2450538233/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1200617093/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (158265423/1250000000) := imul_nn (1200617093/10000000000) (158265423/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (344965893/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3317943157/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (848368781/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (702849509/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (8347/32768) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp152 rp153 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136054179883357383357/4096000000000000000) := imul_nn (16997480641224610909/512000000000000000) (136054179883357383357/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (934425/524288) (944103/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3669/2048) (4839/524288) (by norm_num) hx11
  have hc11r : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262381243/1250000000) := cos_encl2 _ (3669/2048) (isub (-2279258677/10000000000) (-262381243/1250000000) (imul_py (-1094600467/5000000000) (-2189107687/10000000000) pt151.1 hd11.1 (by norm_num)) (imul_px (-90057743/10000000000) (90057743/10000000000) pt151.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444408371/2500000000) := sin_encl2 _ (3669/2048) (iadd (9736806719/10000000000) (2444408371/2500000000) (imul_nn (97570123/100000000) (9757427903/10000000000) pt151.2 hd11.1 (by norm_num)) (imul_nx (-20205581/10000000000) (20205581/10000000000) pt151.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2279258677/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262381243/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9736806719/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444408371/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-147893991/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-534691463/10000000000) := imul_px (-147893991/2500000000) (-534691463/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1240129481/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (634440159/2500000000) := imul_nn (1240129481/5000000000) (634440159/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (108407559/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1391625847/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3328627743/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1971729827/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4066765/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp155 rp156 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140991118402371999927/4096000000000000000) := imul_nn (35228521574031192151/1024000000000000000) (140991118402371999927/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3131517/1048576) (3151747/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (10115/1048576) (by norm_num) hx12
  have hc12r : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939945319/5000000000) := cos_encl2 _ (767/256) (isub (-990832291/1000000000) (-4939945319/5000000000) (imul_py (-197886739/200000000) (-4946938299/5000000000) pt154.1 hd12.1 (by norm_num)) (imul_px (-349649/250000000) (349649/250000000) pt154.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (772652843/5000000000) := sin_encl2 _ (767/256) (iadd (1354348451/10000000000) (772652843/5000000000) (imul_nn (1449793339/10000000000) (724930399/5000000000) pt154.2 hd12.1 (by norm_num)) (imul_nx (-11930611/1250000000) (11930611/1250000000) pt154.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-990832291/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4939945319/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1354348451/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (772652843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-612210807/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-299358319/1250000000) := imul_px (-612210807/2500000000) (-299358319/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (82072867/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (381922491/10000000000) := imul_nn (82072867/2500000000) (381922491/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-17543253/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (194192571/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3656919211/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (865076429/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3885293/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14553266159306081577/409600000000000000) := imul_nn (36363287040718912023/1024000000000000000) (14553266159306081577/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4314753/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8407/2048) (10369/1048576) (by norm_num) hx13
  have hc13r : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2812968303/5000000000) := cos_encl2 _ (8407/2048) (isub (-2894306477/5000000000) (-2812968303/5000000000) (imul_py (-2853707153/5000000000) (-2853567627/5000000000) pt157.1 hd13.1 (by norm_num)) (imul_nx (-10149831/1250000000) (10149831/1250000000) pt157.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077229171/5000000000) := sin_encl2 _ (8407/2048) (iadd (-165354741/200000000) (-4077229171/5000000000) (imul_py (-8211298433/10000000000) (-8210896959/10000000000) pt157.2 hd13.1 (by norm_num)) (imul_nx (-56438617/10000000000) (56438617/10000000000) pt157.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2894306477/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2812968303/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-165354741/200000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077229171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-683835579/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1302862889/10000000000) := imul_px (-683835579/5000000000) (-1302862889/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-976705957/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-236052721/1250000000) := imul_px (-976705957/5000000000) (-236052721/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-824181603/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-914477747/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1703507297/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2436960377/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (465563/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp161 rp162 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18717184228136356041/512000000000000000) := imul_nn (467673947024277683/12800000000000000) (18717184228136356041/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2684689/524288) (2695407/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (5359/524288) (by norm_num) hx14
  have hc14r : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (32476781/78125000) := cos_encl2 _ (2627/512) (isub (3970025967/10000000000) (32476781/78125000) (imul_nn (2031710413/5000000000) (4063633109/10000000000) pt160.1 hd14.1 (by norm_num)) (imul_nx (-93394859/10000000000) (93394859/10000000000) pt160.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9095102177/10000000000) := sin_encl2 _ (2627/512) (iadd (-1835730439/2000000000) (-9095102177/10000000000) (imul_py (-1827423169/2000000000) (-9136638527/10000000000) pt160.2 hd14.1 (by norm_num)) (imul_px (-830727/200000000) (830727/200000000) pt160.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3970025967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (32476781/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1835730439/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9095102177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (55083549/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (471038329/5000000000) := imul_nn (55083549/625000000) (471038329/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2080090403/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2019092109/10000000000) := imul_px (-2080090403/10000000000) (-2019092109/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-383513211/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (27598911/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-188291553/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (104467067/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (27975/131072) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp164 rp165 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600203360782769601/16000000000000000) := imul_nn (38392027701012718967/1024000000000000000) (600203360782769601/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1592803/262144) (1598237/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (2717/262144) (by norm_num) hx15
  have hc15r : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4913657007/5000000000) := cos_encl2 _ (12465/2048) (isub (2446565877/2500000000) (4913657007/5000000000) (imul_nn (9806525383/10000000000) (9807052139/10000000000) pt163.1 hd15.1 (by norm_num)) (imul_nx (-32419/16000000) (32419/16000000) pt163.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370634723/2000000000) := sin_encl2 _ (12465/2048) (iadd (-2056569641/10000000000) (-370634723/2000000000) (imul_py (-195492413/1000000000) (-977409563/5000000000) pt163.2 hd15.1 (by norm_num)) (imul_px (-101645511/10000000000) (101645511/10000000000) pt163.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2446565877/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4913657007/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2056569641/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-370634723/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1044352423/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1071158751/5000000000) := imul_nn (1044352423/5000000000) (1071158751/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-448324449/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-395527129/10000000000) := imul_px (-448324449/10000000000) (-395527129/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (165209803/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2169916413/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-164981511/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (22341139/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-949338431/10000000000) (-567908697/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-714178921/625000000) (309476047/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (3133057269/1000000000) (3213476253/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (18954371523/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (796908247/250000000) := iadd (18954371523/10000000000) (796908247/250000000) (iadd (-12376201167/10000000000) (-5168653/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18298276383/10000000000) (30058322109/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-9774249/10000000000) (11278033/312500000) hM hI15 (by norm_num)
  have f3 := icmul (-1344973347/2000000000) (-1186581387/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (11935143131/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (36792963093/10000000000) := isub (11935143131/5000000000) (36792963093/10000000000) (isub (17937379327/10000000000) (15034048179/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (73/128) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-234315977/2500000000) (-897490363/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-6210322489/10000000000) (-5475964949/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-7147586397/10000000000) (-398340957/625000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14458773731/5000000000) (14838006927/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (169953063/10000000000) (196141947/10000000000) hM hi15 (by norm_num)
  have hYI := isub (5744281103/2000000000) (29506060791/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-623779297/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384271172643/2000000000) (-191918152809/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17305908203/10000000000) (9739894867/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-205807714667/5000000000) (-400860375807/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-4366633/50000000) (-342247809/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-206244377967/5000000000) (-16061794857/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (451836679/1250000000) (4173189449/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (75908835983/10000000000) (86139080871/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-82524387439/10000000000) (-35867823267/5000000000) g3 g4 (by norm_num)
  have hPR2 : (19849494979/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (16609659119/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4329393523/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (22033728967/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19849494979/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4329393523/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (73/128) (56739/4096) (1828685/8388608) (19849494979/10000000000) (4329393523/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_G4x_c45
end EM

#print axioms EM.RB2_G4x_c45.tile0
#print axioms EM.RB2_G4x_c45.tile1
#print axioms EM.RB2_G4x_c45.tile2
#print axioms EM.RB2_G4x_c45.tile3
#print axioms EM.RB2_G4x_c45.tile4
#print axioms EM.RB2_G4x_c45.tile5
