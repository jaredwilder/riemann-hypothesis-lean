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
namespace RB2_G4x_c47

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

theorem pt0 : ((-9844174017/10000000000) ≤ Real.cos (1699/512) ∧ Real.cos (1699/512) ≤ (-153815219/156250000)) ∧ ((-70339041/400000000) ≤ Real.sin (1699/512) ∧ Real.sin (1699/512) ≤ (-219809503/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (75/128) 75 128 (2794313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 74 128 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (75/128) 75 128 (8813665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 74 128 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9379922561/10000000000) ≤ Real.cos (725/2048) ∧ Real.cos (725/2048) ≤ (4689961281/5000000000)) ∧ ((3466562091/10000000000) ≤ Real.sin (725/2048) ∧ Real.sin (725/2048) ≤ (866640523/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (75/128) 75 128 (3723233/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 74 128 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (75/128) 75 128 (6533817/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 74 128 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9514232041/10000000000) ≤ Real.cos (12227/2048) ∧ Real.cos (12227/2048) ≤ (4757116021/5000000000)) ∧ ((-615772317/2000000000) ≤ Real.sin (12227/2048) ∧ Real.sin (12227/2048) ≤ (-192428849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (75/128) 75 128 (2935903/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 74 128 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (75/128) 75 128 (5364695/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 74 128 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (75/128) 75 128 (1240239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 74 128 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5574590043/10000000000) ≤ Real.cos (5431/1024) ∧ Real.cos (5431/1024) ≤ (1393647511/2500000000)) ∧ ((-8302044679/10000000000) ≤ Real.sin (5431/1024) ∧ Real.sin (5431/1024) ≤ (-4151022339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (75/128) 75 128 (2315065/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 74 128 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8870039417/10000000000) ≤ Real.cos (983/2048) ∧ Real.cos (983/2048) ≤ (4435019709/5000000000)) ∧ ((4617618513/10000000000) ≤ Real.sin (983/2048) ∧ Real.sin (983/2048) ≤ (2308809257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (75/128) 75 128 (4352935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 74 128 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (75/128) 75 128 (4116505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 74 128 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9908023727/10000000000) ≤ Real.cos (1539/512) ∧ Real.cos (1539/512) ≤ (-4954011863/5000000000)) ∧ ((676584407/5000000000) ≤ Real.sin (1539/512) ∧ Real.sin (1539/512) ≤ (270633763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (75/128) 75 128 (977973/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 74 128 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5626954971/10000000000) ≤ Real.cos (8427/2048) ∧ Real.cos (8427/2048) ≤ (-562695497/1000000000)) ∧ ((-8266642473/10000000000) ≤ Real.sin (8427/2048) ∧ Real.sin (8427/2048) ≤ (-1033330309/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (75/128) 75 128 (933165/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 74 128 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4157108967/10000000000) ≤ Real.cos (10529/2048) ∧ Real.cos (10529/2048) ≤ (519638621/1250000000)) ∧ ((-9094968117/10000000000) ≤ Real.sin (10529/2048) ∧ Real.sin (10529/2048) ≤ (-2273742029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (75/128) 75 128 (1787023/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 74 128 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9826581831/10000000000) ≤ Real.cos (6243/1024) ∧ Real.cos (6243/1024) ≤ (1228322729/1250000000)) ∧ ((-1854262527/10000000000) ≤ Real.sin (6243/1024) ∧ Real.sin (6243/1024) ≤ (-927131263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (75/128) 75 128 (3432445/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3505843/16777216) :=
  rpow_hi 15 (by norm_num) (37/64) 74 128 (3505843/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3799881973/5000000000) ≤ Real.cos (1449/2048) ∧ Real.cos (1449/2048) ≤ (7599763947/10000000000)) ∧ ((6499506747/10000000000) ≤ Real.sin (1449/2048) ∧ Real.sin (1449/2048) ≤ (1624876687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (75/128) 75 128 (3305069/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1688723/8388608) :=
  rpow_hi 16 (by norm_num) (37/64) 74 128 (1688723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((23430901/1000000000) ≤ Real.cos (3169/2048) ∧ Real.cos (3169/2048) ≤ (234309011/10000000000)) ∧ ((9997254587/10000000000) ≤ Real.sin (3169/2048) ∧ Real.sin (3169/2048) ≤ (2499313647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (75/128) 75 128 (1594863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3261121/16777216) :=
  rpow_hi 17 (by norm_num) (37/64) 74 128 (3261121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-6951001091/10000000000) ≤ Real.cos (4791/2048) ∧ Real.cos (4791/2048) ≤ (-695100109/1000000000)) ∧ ((7189129561/10000000000) ≤ Real.sin (4791/2048) ∧ Real.sin (4791/2048) ≤ (3594564781/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (75/128) 75 128 (3084667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (197195/1048576) :=
  rpow_hi 18 (by norm_num) (37/64) 74 128 (197195/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-4992791963/5000000000) ≤ Real.cos (1581/512) ∧ Real.cos (1581/512) ≤ (-399423357/400000000)) ∧ ((536762203/10000000000) ≤ Real.sin (1581/512) ∧ Real.sin (1581/512) ≤ (134190551/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-((75/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (75/128) 75 128 (747119/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (382253/2097152) :=
  rpow_hi 19 (by norm_num) (37/64) 74 128 (382253/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 76 128 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((2:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (11177257/16777216) :=
  rpow_hi 2 (by norm_num) (75/128) 75 128 (11177257/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 76 128 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4406835/8388608) :=
  rpow_hi 3 (by norm_num) (75/128) 75 128 (4406835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 76 128 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((4:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (7446471/16777216) :=
  rpow_hi 4 (by norm_num) (75/128) 75 128 (7446471/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 76 128 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((5:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3266911/8388608) :=
  rpow_hi 5 (by norm_num) (75/128) 75 128 (3266911/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 76 128 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((6:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (5871811/16777216) :=
  rpow_hi 6 (by norm_num) (75/128) 75 128 (5871811/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 76 128 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1341175/4194304) :=
  rpow_hi 7 (by norm_num) (75/128) 75 128 (1341175/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 76 128 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((8:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4960961/16777216) :=
  rpow_hi 8 (by norm_num) (75/128) 75 128 (4960961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 76 128 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((9:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (4630135/16777216) :=
  rpow_hi 9 (by norm_num) (75/128) 75 128 (4630135/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 76 128 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((10:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1088235/4194304) :=
  rpow_hi 10 (by norm_num) (75/128) 75 128 (1088235/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 76 128 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((11:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (2058255/8388608) :=
  rpow_hi 11 (by norm_num) (75/128) 75 128 (2058255/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 76 128 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((12:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3911897/16777216) :=
  rpow_hi 12 (by norm_num) (75/128) 75 128 (3911897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 76 128 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((13:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3732665/16777216) :=
  rpow_hi 13 (by norm_num) (75/128) 75 128 (3732665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 76 128 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((14:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3574051/16777216) :=
  rpow_hi 14 (by norm_num) (75/128) 75 128 (3574051/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (19/32) 76 128 (3360589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((15:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1716225/8388608) :=
  rpow_hi 15 (by norm_num) (75/128) 75 128 (1716225/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (19/32) 76 128 (404281/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((16:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (1652537/8388608) :=
  rpow_hi 16 (by norm_num) (75/128) 75 128 (1652537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (19/32) 76 128 (3119899/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((17:ℕ)):ℝ)^(-((75/128):ℝ)) ≤ (3189731/16777216) :=
  rpow_hi 17 (by norm_num) (75/128) 75 128 (3189731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-2457533911/2500000000) ≤ Real.cos (1703/512) ∧ Real.cos (1703/512) ≤ (-9830135643/10000000000)) ∧ ((-458832297/2500000000) ≤ Real.sin (1703/512) ∧ Real.sin (1703/512) ≤ (-1835329187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-4441785209/5000000000) ≤ Real.cos (5457/2048) ∧ Real.cos (5457/2048) ≤ (-8883570417/10000000000)) ∧ ((4591533147/10000000000) ≤ Real.sin (5457/2048) ∧ Real.sin (5457/2048) ≤ (1147883287/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((4662307373/5000000000) ≤ Real.cos (757/2048) ∧ Real.cos (757/2048) ≤ (9324614747/10000000000)) ∧ ((1806347131/5000000000) ≤ Real.sin (757/2048) ∧ Real.sin (757/2048) ≤ (3612694263/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-4744131601/5000000000) ≤ Real.cos (1773/512) ∧ Real.cos (1773/512) ≤ (-9488263201/10000000000)) ∧ ((-1578991879/5000000000) ≤ Real.sin (1773/512) ∧ Real.sin (1773/512) ≤ (-3157983757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((95753677/100000000) ≤ Real.cos (12269/2048) ∧ Real.cos (12269/2048) ≤ (9575367701/10000000000)) ∧ ((-1441555879/5000000000) ≤ Real.sin (12269/2048) ∧ Real.sin (12269/2048) ≤ (-2883111757/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-2705172137/10000000000) ≤ Real.cos (1889/1024) ∧ Real.cos (1889/1024) ≤ (-338146517/1250000000)) ∧ ((481357569/500000000) ≤ Real.sin (1889/1024) ∧ Real.sin (1889/1024) ≤ (9627151381/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-1062896807/1250000000) ≤ Real.cos (7569/2048) ∧ Real.cos (7569/2048) ≤ (-1700634891/2000000000)) ∧ ((-210508049/400000000) ≤ Real.sin (7569/2048) ∧ Real.sin (7569/2048) ≤ (-657837653/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((288979033/500000000) ≤ Real.cos (10913/2048) ∧ Real.cos (10913/2048) ≤ (5779580661/10000000000)) ∧ ((-4080332321/5000000000) ≤ Real.sin (10913/2048) ∧ Real.sin (10913/2048) ≤ (-8160664641/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((8745216737/10000000000) ≤ Real.cos (1037/2048) ∧ Real.cos (1037/2048) ≤ (4372608369/5000000000)) ∧ ((4849864349/10000000000) ≤ Real.sin (1037/2048) ∧ Real.sin (1037/2048) ≤ (96997287/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-1270129301/5000000000) ≤ Real.cos (3743/2048) ∧ Real.cos (3743/2048) ≤ (-2540258601/10000000000)) ∧ ((9671974267/10000000000) ≤ Real.sin (3743/2048) ∧ Real.sin (3743/2048) ≤ (2417993567/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-9942367717/10000000000) ≤ Real.cos (3107/1024) ∧ Real.cos (3107/1024) ≤ (-2485591929/2500000000)) ∧ ((536032691/5000000000) ≤ Real.sin (3107/1024) ∧ Real.sin (3107/1024) ≤ (1072065383/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-1346625681/2500000000) ≤ Real.cos (4243/1024) ∧ Real.cos (4243/1024) ≤ (-5386502723/10000000000)) ∧ ((-52658091/62500000) ≤ Real.sin (4243/1024) ∧ Real.sin (4243/1024) ≤ (-8425294559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((138316253/312500000) ≤ Real.cos (5295/1024) ∧ Real.cos (5295/1024) ≤ (4426120097/10000000000)) ∧ ((-280222883/312500000) ≤ Real.sin (5295/1024) ∧ Real.sin (5295/1024) ≤ (-1793426451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((9878964139/10000000000) ≤ Real.cos (12549/2048) ∧ Real.cos (12549/2048) ≤ (493948207/500000000)) ∧ ((-1551150393/10000000000) ≤ Real.sin (12549/2048) ∧ Real.sin (12549/2048) ≤ (-193893799/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((-9449007631/10000000000) ≤ Real.cos (7117/2048) ∧ Real.cos (7117/2048) ≤ (-944900763/1000000000)) ∧ ((-3273569121/10000000000) ≤ Real.sin (7117/2048) ∧ Real.sin (7117/2048) ≤ (-20459807/62500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((4806944557/5000000000) ≤ Real.cos (12297/2048) ∧ Real.cos (12297/2048) ≤ (1922777823/2000000000)) ∧ ((-550386631/2000000000) ≤ Real.sin (12297/2048) ∧ Real.sin (12297/2048) ≤ (-1375966577/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-2845899591/10000000000) ≤ Real.cos (119/64) ∧ Real.cos (119/64) ≤ (-284589959/1000000000)) ∧ ((958649339/1000000000) ≤ Real.sin (119/64) ∧ Real.sin (119/64) ≤ (9586493391/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-2104977533/2500000000) ≤ Real.cos (7601/2048) ∧ Real.cos (7601/2048) ≤ (-8419910131/10000000000)) ∧ ((-5394915513/10000000000) ≤ Real.sin (7601/2048) ∧ Real.sin (7601/2048) ≤ (-674364439/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((5914257779/10000000000) ≤ Real.cos (10947/2048) ∧ Real.cos (10947/2048) ≤ (295712889/500000000)) ∧ ((-8063594417/10000000000) ≤ Real.sin (10947/2048) ∧ Real.sin (10947/2048) ≤ (-503974651/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((4329309273/5000000000) ≤ Real.cos (1073/2048) ∧ Real.cos (1073/2048) ≤ (8658618547/10000000000)) ∧ ((1250707921/2500000000) ≤ Real.sin (1073/2048) ∧ Real.sin (1073/2048) ≤ (1000566337/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((-2714572361/10000000000) ≤ Real.cos (945/512) ∧ Real.cos (945/512) ≤ (-67864309/250000000)) ∧ ((9624505021/10000000000) ≤ Real.sin (945/512) ∧ Real.sin (945/512) ≤ (4812252511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-4980273501/5000000000) ≤ Real.cos (1563/512) ∧ Real.cos (1563/512) ≤ (-9960547001/10000000000)) ∧ ((887413903/10000000000) ≤ Real.sin (1563/512) ∧ Real.sin (1563/512) ≤ (55463369/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-522092929/1000000000) ≤ Real.cos (4263/1024) ∧ Real.cos (4263/1024) ≤ (-5220929289/10000000000)) ∧ ((-1066110757/1250000000) ≤ Real.sin (4263/1024) ∧ Real.sin (4263/1024) ≤ (-1705777211/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((920947793/2000000000) ≤ Real.cos (10631/2048) ∧ Real.cos (10631/2048) ≤ (2302369483/5000000000)) ∧ ((-1775346491/2000000000) ≤ Real.sin (10631/2048) ∧ Real.sin (10631/2048) ≤ (-4438366227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((9908695283/10000000000) ≤ Real.cos (12591/2048) ∧ Real.cos (12591/2048) ≤ (2477173821/2500000000)) ∧ ((-337060619/2500000000) ≤ Real.sin (12591/2048) ∧ Real.sin (12591/2048) ≤ (-53929699/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6600301481/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6551946783/10000000000) := imul_px (-6600301481/10000000000) (-6551946783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1213379099/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-568103787/5000000000) := imul_px (-1213379099/10000000000) (-568103787/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3399698519/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3448053217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1213379099/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-568103787/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2348369409/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4614951883/10000000000) := imul_px (-2348369409/5000000000) (-4614951883/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (608037213/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1265846821/5000000000) := imul_nn (608037213/2500000000) (1265846821/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1297040299/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-583449333/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1218769753/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (348871517/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4146526183/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4225196319/10000000000) := imul_nn (4146526183/10000000000) (4225196319/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (298798619/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1600384621/10000000000) := imul_nn (298798619/2000000000) (1600384621/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (712371471/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3058297653/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (84773839/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2995870689/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3778194953/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3702298981/10000000000) := imul_px (-3778194953/10000000000) (-3702298981/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-305898443/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-44697033/400000000) := imul_px (-305898443/2500000000) (-44697033/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-928709069/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-40250083/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (372292269/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (29350701/156250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3314697497/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (339185141/1000000000) := imul_nn (3314697497/10000000000) (339185141/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1139267003/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1031590673/10000000000) := imul_px (-1139267003/10000000000) (-1031590673/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (596497107/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1373925041/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (349902073/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (846854191/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-856235959/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-750923153/10000000000) := imul_px (-856235959/10000000000) (-750923153/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3084422067/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1578074659/5000000000) := imul_nn (3084422067/10000000000) (1578074659/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1529752469/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1996926929/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (171716207/500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4003003509/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-653988027/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2526153117/10000000000) := imul_px (-653988027/2500000000) (-2526153117/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-781148679/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-291261563/2000000000) := imul_px (-781148679/5000000000) (-291261563/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1086199639/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-132306547/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (936013391/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1273347847/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (149978451/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1604223309/10000000000) := imul_nn (149978451/1000000000) (1604223309/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2357118497/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1132514353/5000000000) := imul_px (-2357118497/10000000000) (-1132514353/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (413584871/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1074997121/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-97018343/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (70416747/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1139958593/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2364640057/10000000000) := imul_nn (1139958593/5000000000) (2364640057/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (578670859/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (78817893/625000000) := imul_nn (578670859/5000000000) (78817893/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2693502057/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1719818589/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (672250003/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (385688319/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-153312101/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51437921/1000000000) := imul_px (-153312101/2500000000) (-51437921/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (475737769/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (12224411/50000000) := imul_nn (475737769/2000000000) (12224411/50000000) hp11 hs11 (by norm_num)
  have hS11 : (2080253653/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (182828623/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (95341839/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (996908869/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2361605939/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2303834337/10000000000) := imul_px (-2361605939/10000000000) (-2303834337/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (271708689/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (183153147/5000000000) := imul_nn (271708689/10000000000) (183153147/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-140676143/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (621423631/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3322647537/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (435394177/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1314127749/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1215516901/10000000000) := imul_px (-1314127749/10000000000) (-1215516901/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-950763621/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1814234087/10000000000) := imul_px (-950763621/5000000000) (-1814234087/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-319096007/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-59409327/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (284224059/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2539707683/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (169325633/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (943627761/10000000000) := imul_nn (169325633/2000000000) (943627761/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-997979467/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1919384047/10000000000) := imul_px (-997979467/5000000000) (-1919384047/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-74885187/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (349534491/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-574838639/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (155080909/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (400434619/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2061391349/10000000000) := imul_nn (400434619/2000000000) (2061391349/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-429787681/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-337855671/10000000000) := imul_px (-429787681/10000000000) (-337855671/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (50132849/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (30136573/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-12557829/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (56493593/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3305069/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1688723/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (19653495157590031517/512000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719787/1048576) (763989/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1449/2048) (22101/1048576) (by norm_num) hx16
  have hc16r : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868377533/5000000000) := cos_encl2 _ (1449/2048) (isub (3730542371/5000000000) (3868377533/5000000000) (imul_nn (7598075861/10000000000) (7599763947/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-136991119/10000000000) (136991119/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6659688159/10000000000) := sin_encl2 _ (1449/2048) (iadd (1584470411/2500000000) (6659688159/10000000000) (imul_nn (1299612611/2000000000) (1624876687/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-160181411/10000000000) (160181411/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3868377533/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6659688159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (146981477/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1557497529/10000000000) := imul_nn (146981477/1000000000) (1557497529/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1248546609/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1340671607/10000000000) := imul_nn (1248546609/10000000000) (1340671607/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (544627199/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3968423369/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (243920289/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (405784893/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1594863/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3261121/16777216) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (10041616394667911963/256000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (800001/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3169/2048) (11263/524288) (by norm_num) hx17
  have hc17r : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (44907471/1000000000) := cos_encl2 _ (3169/2048) (isub (4872311/2500000000) (44907471/1000000000) (imul_nn (234254943/10000000000) (234309011/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-214765699/10000000000) (214765699/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500572031/2500000000) := sin_encl2 _ (3169/2048) (iadd (4994957101/5000000000) (2500572031/2500000000) (imul_nn (4997473869/5000000000) (2499313647/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-78649/156250000) (78649/156250000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (44907471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500572031/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (3705343/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (43645113/5000000000) := imul_nn (3705343/10000000000) (43645113/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (949653657/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1944224349/10000000000) := imul_nn (949653657/5000000000) (1944224349/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1363420669/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (811142719/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2143227603/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3567363921/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3084667/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (197195/1048576) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (5122100051460073831/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (820432023479080481/20480000000000000) := imul_nn (5122100051460073831/128000000000000000) (820432023479080481/20480000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2429855/1048576) (2476129/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4791/2048) (23137/1048576) (by norm_num) hx18
  have hc18r : (-1421926081/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3395339827/5000000000) := cos_encl2 _ (4791/2048) (isub (-1421926081/2000000000) (-3395339827/5000000000) (imul_py (-6951001091/10000000000) (-868663621/1250000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-79314657/5000000000) (79314657/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (14068009/20000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835626133/2500000000) := sin_encl2 _ (4791/2048) (iadd (14068009/20000000) (1835626133/2500000000) (imul_nn (718737947/1000000000) (3594564781/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-15337497/1000000000) (15337497/1000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1421926081/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3395339827/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (14068009/20000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1835626133/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1337035721/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-624268813/5000000000) := imul_px (-1337035721/10000000000) (-624268813/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1293275449/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (43150937/312500000) := imul_nn (1293275449/10000000000) (43150937/312500000) hp18 hs18 (by norm_num)
  have hS18 : (1389805617/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2807175969/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (859125763/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (989638781/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (747119/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (382253/2097152) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (41743311407629279323/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2089447510591620809/51200000000000000) := imul_nn (41743311407629279323/1024000000000000000) (2089447510591620809/51200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1607133/524288) (1630755/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1581/512) (11811/524288) (by norm_num) hx19
  have hc19r : (-4998837971/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9970958081/10000000000) := cos_encl2 _ (1581/512) (isub (-4998837971/5000000000) (-9970958081/10000000000) (imul_py (-4992791963/5000000000) (-9983050097/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-755751/625000000) (755751/625000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (311673813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (761714391/10000000000) := sin_encl2 _ (1581/512) (iadd (311673813/10000000000) (761714391/10000000000) (imul_nn (268313/5000000) (134190551/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-224952187/10000000000) (224952187/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4998837971/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9970958081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (311673813/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (761714391/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1822300731/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-222012169/1250000000) := imul_px (-1822300731/10000000000) (-222012169/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (1734923/312500000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (138839537/10000000000) := imul_nn (1734923/312500000) (138839537/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-216247557/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1031078617/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (873005147/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2543516721/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-108746573/2500000000) (182458877/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (48346070191/10000000000) (35252794007/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-34623713889/10000000000) (-4218231211/1250000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1328737001/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (36942197203/10000000000) := iadd (1328737001/1000000000) (36942197203/10000000000) (iadd (47911083899/10000000000) (70688046891/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-119886463/200000000) (1786326083/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1073046117/5000000000) (-722957387/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (32963537/312500000) (2637951203/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-7186359579/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7690933857/5000000000) := isub (-7186359579/10000000000) (7690933857/5000000000) (isub (-568551047/1250000000) (8218350449/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (735415309/10000000000) (768783121/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (153725021/2000000000) (1924297001/10000000000) hT hi19 (by norm_num)
  have hY := iadd (752020207/5000000000) (1346540061/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25256838989/10000000000) (-12294791093/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-5857293/1000000000) (-22987729/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-1261692563/500000000) (-3066376157/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923430025579/10000000000) (-1919158334731/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21632385253/10000000000) (4764328003/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (170430601819/5000000000) (87626698541/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (15012209/1250000000) (82684637/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (34098130131/1000000000) (43854691589/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2170509601/5000000000) (-480265277/1250000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-26704813421/10000000000) (-10654694193/10000000000) hw hi19 (by norm_num)
  have hZI := isub (6313674991/10000000000) (4572538241/2000000000) g3 g4 (by norm_num)
  have hPR2 : (3359090493/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (7545787621/2000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1021367321/2000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (14049534153/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3359090493/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1021367321/2000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (37/64) (75/128) (28385/2048) (382253/2097152) (3359090493/2500000000) (1021367321/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3282328141/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6516562261/10000000000) := imul_px (-3282328141/5000000000) (-6516562261/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-301706549/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-565035679/5000000000) := imul_px (-301706549/2500000000) (-565035679/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1717671859/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3483437739/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-301706549/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-565035679/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4656599897/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2287755881/5000000000) := imul_px (-4656599897/10000000000) (-2287755881/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (602840829/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (251005747/1000000000) := imul_nn (602840829/2500000000) (251005747/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1221256179/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1092074023/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7528357/62500000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (21562283/156250000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1025464997/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2089841211/5000000000) := imul_nn (1025464997/2500000000) (2089841211/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (369474967/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1583145247/10000000000) := imul_nn (369474967/2500000000) (1583145247/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2880603809/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3087608399/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (670609247/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2963131359/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-233186619/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-182801939/500000000) := imul_px (-233186619/625000000) (-182801939/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-241660961/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1103463597/10000000000) := imul_px (-241660961/2000000000) (-1103463597/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-170076419/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-568430381/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1474132183/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (929833881/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1634310783/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1672351399/5000000000) := imul_nn (1634310783/5000000000) (1672351399/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1123430561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-508625527/5000000000) := imul_px (-1123430561/10000000000) (-508625527/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2418239471/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2776272417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (175350811/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (210604177/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-210829367/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-739593717/10000000000) := imul_px (-210829367/2500000000) (-739593717/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (303788633/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3108530801/10000000000) := imul_nn (303788633/1000000000) (3108530801/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1574922003/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (20366787/100000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (211786747/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3950947509/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-643449433/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-621361397/2500000000) := imul_px (-643449433/2500000000) (-621361397/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1537121947/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1432840239/10000000000) := imul_px (-1537121947/10000000000) (-1432840239/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-998875729/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-56095861/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (370293201/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (251810727/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1474259089/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (19711507/125000000) := imul_nn (1474259089/10000000000) (19711507/125000000) hp9 hc9 (by norm_num)
  have hi9 : (-579250501/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2226479293/10000000000) := imul_px (-579250501/2500000000) (-2226479293/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (1485573/31250000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (141019209/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-465535999/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (291627977/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (559817591/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1161241589/5000000000) := imul_nn (559817591/2500000000) (1161241589/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1136708397/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (619301801/5000000000) := imul_nn (1136708397/10000000000) (619301801/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (678663431/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (69012737/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (335586199/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1530231579/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp72 rp73 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-300933563/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-126208187/2500000000) := imul_px (-300933563/5000000000) (-126208187/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1167271153/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2399507629/10000000000) := imul_nn (1167271153/5000000000) (2399507629/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1056393299/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1472902051/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (187857169/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (491217401/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1158100697/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2259540839/10000000000) := imul_px (-1158100697/5000000000) (-2259540839/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (13324241/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (359263641/10000000000) := imul_nn (13324241/500000000) (359263641/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-50853699/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (686263263/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (818049881/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4289002849/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1288056499/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-595701007/5000000000) := imul_px (-1288056499/10000000000) (-595701007/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-465950613/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-222280141/1250000000) := imul_px (-465950613/2500000000) (-222280141/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-298294259/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-505138751/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (88024817/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2510761721/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp78 rp79 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (829351393/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (924371419/10000000000) := imul_nn (829351393/10000000000) (924371419/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-195522797/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-470054003/2500000000) := imul_px (-195522797/1000000000) (-470054003/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-331059951/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (104808167/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-273415449/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (630545709/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp80 rp81 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (392051781/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2018237193/10000000000) := imul_nn (392051781/2000000000) (2018237193/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-420790299/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-330782883/10000000000) := imul_px (-420790299/10000000000) (-330782883/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1298139003/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2437469861/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-967621197/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (149881413/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (404281/2097152) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1652537/8388608) := rpow_mid 16 (by norm_num) rp82 rp83 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (19653495157590031517/512000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719787/1048576) (763989/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1449/2048) (22101/1048576) (by norm_num) hx16
  have hc16r : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868377533/5000000000) := cos_encl2 _ (1449/2048) (isub (3730542371/5000000000) (3868377533/5000000000) (imul_nn (7598075861/10000000000) (7599763947/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-136991119/10000000000) (136991119/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6659688159/10000000000) := sin_encl2 _ (1449/2048) (iadd (1584470411/2500000000) (6659688159/10000000000) (imul_nn (1299612611/2000000000) (1624876687/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-160181411/10000000000) (160181411/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3868377533/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6659688159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1438319587/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (190515429/1250000000) := imul_nn (1438319587/10000000000) (190515429/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1221792759/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (655971831/5000000000) := imul_nn (1221792759/10000000000) (655971831/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (273645859/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3961593293/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (127085781/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (201463311/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3119899/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (3189731/16777216) := rpow_mid 17 (by norm_num) rp84 rp85 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (10041616394667911963/256000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (800001/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3169/2048) (11263/524288) (by norm_num) hx17
  have hc17r : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (44907471/1000000000) := cos_encl2 _ (3169/2048) (isub (4872311/2500000000) (44907471/1000000000) (imul_nn (234254943/10000000000) (234309011/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-214765699/10000000000) (214765699/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500572031/2500000000) := sin_encl2 _ (3169/2048) (iadd (4994957101/5000000000) (2500572031/2500000000) (imul_nn (4997473869/5000000000) (2499313647/2500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-78649/156250000) (78649/156250000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (44907471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500572031/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (3624229/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (42689667/5000000000) := imul_nn (3624229/10000000000) (42689667/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (464432289/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1901662857/10000000000) := imul_nn (464432289/2500000000) (1901662857/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2740082819/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4046972627/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1055950359/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (702673869/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-418924901/2500000000) (-222631729/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29238687967/10000000000) (48694818779/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (61611893/10000000000) (725724339/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (431634379/156250000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (12258277203/2500000000) := iadd (431634379/156250000) (12258277203/2500000000) (iadd (27562988363/10000000000) (23790830067/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37935697387/10000000000) (28045243657/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-290950899/2000000000) (-428979833/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (7895348913/2500000000) (32328268569/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1616347121/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (25963846157/10000000000) := isub (1616347121/2500000000) (25963846157/10000000000) (isub (38793657053/10000000000) (57545241809/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-35352381/10000000000) (-1472343/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (50233891/19531250) (13178393603/5000000000) hT hi17 (by norm_num)
  have hY := iadd (25684399811/10000000000) (26355314863/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (50176459/10000000000) (1183345897/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-787407277/10000000000) (-754702469/10000000000) hM hi17 (by norm_num)
  have hYI := isub (50304933/625000000) (985376587/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480854149461/2500000000) (-479786226749/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (23795623779/10000000000) (25987243653/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16422002813/10000000000) (-347771031/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (4420582407/10000000000) (2470948801/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-6000710203/5000000000) (212317777/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4312039/5000000000) (55469339/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-182884495133/5000000000) (-356525144831/10000000000) hw hi17 (by norm_num)
  have hZI := isub (356533768909/10000000000) (182995433811/5000000000) g3 g4 (by norm_num)
  have hPR2 : (14388112331/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (4526465547/1250000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (144554529/200000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (13677739787/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14388112331/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (144554529/200000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (75/128) (19/32) (28385/2048) (3189731/16777216) (14388112331/10000000000) (144554529/200000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt86.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3294010111/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6545525563/10000000000) := imul_px (-3294010111/5000000000) (-6545525563/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-62395457/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1204277787/10000000000) := imul_px (-62395457/500000000) (-1204277787/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1705989889/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3454474437/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-62395457/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1204277787/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4717561689/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4656422089/10000000000) := imul_px (-4717561689/10000000000) (-4656422089/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1195986613/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (306645043/1250000000) := imul_nn (1195986613/5000000000) (306645043/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1305581911/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-300486913/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (572032043/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1248882557/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt88.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4130057653/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2096197317/5000000000) := imul_nn (4130057653/10000000000) (2096197317/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (79068129/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (410815497/2500000000) := imul_nn (79068129/500000000) (410815497/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1412237871/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1495223491/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1362713333/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (578428909/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-37498039/100000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-921827137/2500000000) := imul_px (-37498039/100000000) (-921827137/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-253820771/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1206457387/10000000000) := imul_px (-253820771/2000000000) (-1206457387/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-462664079/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-348430783/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1456322811/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (842843579/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3344286103/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3405483479/10000000000) := imul_nn (3344286103/10000000000) (3405483479/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-104647909/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-197229533/2000000000) := imul_px (-104647909/1000000000) (-197229533/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (483791589/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2708621913/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (409843721/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (699539493/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-225364653/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-168426973/2000000000) := imul_px (-225364653/2500000000) (-168426973/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3071879773/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3132063521/10000000000) := imul_nn (3071879773/10000000000) (3132063521/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1517499333/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (233310881/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1740861747/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1915801507/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt92.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-642038951/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1250930297/5000000000) := imul_px (-642038951/2500000000) (-1250930297/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-160203539/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1536052059/10000000000) := imul_px (-160203539/1000000000) (-1536052059/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1050656471/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-317686773/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (234961013/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (459110191/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (787901761/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (821077169/5000000000) := imul_nn (787901761/5000000000) (821077169/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2304966887/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2238498507/10000000000) := imul_px (-2304966887/10000000000) (-2238498507/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (525147051/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (125847599/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-425278783/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1782889/312500000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1128938637/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2321407287/10000000000) := imul_nn (1128938637/5000000000) (2321407287/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (619195027/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (325352293/2500000000) := imul_nn (619195027/5000000000) (325352293/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (111320973/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3328188079/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (813111271/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (67923081/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-26282301/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-120336369/2000000000) := imul_px (-26282301/400000000) (-120336369/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (473475531/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2423796101/10000000000) := imul_nn (473475531/2000000000) (2423796101/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (5314917/25000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1363253117/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1590244463/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3782257721/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-73941769/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-231571299/1000000000) := imul_px (-73941769/312500000) (-231571299/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (113801291/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (867703/31250000) := imul_nn (113801291/5000000000) (867703/31250000) hp12 hs12 (by norm_num)
  have hS12 : (-15010613/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (102698311/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (852022877/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4059922681/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt97.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1241382797/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1180009481/10000000000) := imul_px (-1241382797/10000000000) (-1180009481/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-120275031/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-931337597/5000000000) := imul_px (-120275031/625000000) (-931337597/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-296310521/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-769216237/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (370922753/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2197247487/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt98.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt98.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt98.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt98.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (923497819/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (122786367/1250000000) := imul_nn (923497819/10000000000) (122786367/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-391962491/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1900617317/10000000000) := imul_px (-391962491/2000000000) (-1900617317/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-279027393/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (213074699/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-476121443/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (29663017/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt99.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt99.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt99.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt99.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1008872307/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2067704541/10000000000) := imul_nn (1008872307/5000000000) (2067704541/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-86370069/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-296434381/10000000000) := imul_px (-86370069/2500000000) (-296434381/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (364922457/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (57019481/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-821601719/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (195789/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-481101871/5000000000) (-604402819/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-455740227/400000000) (2715091/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (3026616921/1000000000) (6203113623/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (17910459793/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (30413880387/10000000000) := iadd (17910459793/10000000000) (30413880387/10000000000) (iadd (-12355709417/10000000000) (-37605483/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20231101449/10000000000) (31628550199/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-82599/10000000000) (173306613/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-259110207/500000000) (-889303143/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (12165501969/5000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (18405418469/5000000000) := isub (12165501969/5000000000) (18405418469/5000000000) (isub (19884488223/10000000000) (15814316399/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-436156427/5000000000) (-835472379/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4790924111/10000000000) (-513567499/1250000000) hT hi15 (by norm_num)
  have hY := iadd (-1132647393/2000000000) (-4944012371/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13982832243/5000000000) (1792109461/625000000) hT hr15 (by norm_num)
  have v2 := imul_nx (3068559/250000000) (36437373/2500000000) hM hi15 (by norm_num)
  have hYI := isub (13909957497/5000000000) (3568876127/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-240691065863/1250000000) (-1923351900577/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2707004547/1250000000) (23834648133/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-398142407891/10000000000) (-388083293821/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-411720041/5000000000) (-641959373/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-398965847973/10000000000) (-194362626597/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (174785403/400000000) (2464150509/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (57014763009/10000000000) (66523212693/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-31076788809/5000000000) (-52086461991/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4541497261/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (31085914131/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (606887611/625000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (353304847/156250000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4541497261/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (606887611/625000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (37/64) (75/128) (56801/4096) (3505843/16777216) (4541497261/2500000000) (606887611/625000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (75/128)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-53/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2794313/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt100.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt100.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt100.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt100.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3290631289/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3269462693/5000000000) := imul_px (-3290631289/5000000000) (-3269462693/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-6412053/50000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-248055577/2000000000) := imul_px (-6412053/50000000) (-248055577/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (1709368711/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1730537307/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-6412053/50000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-248055577/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8813665/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt101.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt101.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt101.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt101.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4737393567/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2338241159/5000000000) := imul_px (-4737393567/10000000000) (-2338241159/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2353129571/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1207013833/5000000000) := imul_nn (2353129571/10000000000) (1207013833/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-263731229/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-151925963/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1070718971/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1173749781/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3723233/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt102.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2056533869/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52198591/125000000) := imul_nn (2056533869/5000000000) (52198591/125000000) hp4 hc4 (by norm_num)
  have hi4 : (1623543411/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (105390509/625000000) := imul_nn (1623543411/10000000000) (105390509/625000000) hp4 hs4 (by norm_num)
  have hS4 : (2794411593/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (370059947/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1347131191/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (114399917/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6533817/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt103.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt103.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3734577723/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3671769527/10000000000) := imul_px (-3734577723/10000000000) (-3671769527/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1314493791/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1251662423/10000000000) := imul_px (-1314493791/10000000000) (-1251662423/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-94016613/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-711289951/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1379768591/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (804167751/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2935903/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3358057717/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3418860949/10000000000) := imul_nn (3358057717/10000000000) (3418860949/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1000095771/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-235016379/2500000000) := imul_px (-1000095771/10000000000) (-235016379/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2417891587/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1353785499/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (18983641/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (334134993/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5364695/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt105.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-473478553/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-443660031/5000000000) := imul_px (-473478553/5000000000) (-443660031/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1529286437/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3119175329/10000000000) := imul_nn (1529286437/5000000000) (3119175329/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1470934481/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (227531367/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1719122847/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (757489063/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1240239/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt106.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt106.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt106.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt106.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2543631051/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-619186699/2500000000) := imul_px (-2543631051/10000000000) (-619186699/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1641856119/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-787530423/5000000000) := imul_px (-1641856119/10000000000) (-787530423/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-107269657/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-32824793/500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (71855583/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2212384469/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2315065/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt107.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt107.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt107.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt107.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1613133973/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (839899251/5000000000) := imul_nn (1613133973/10000000000) (839899251/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2278083233/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-138209167/625000000) := imul_px (-2278083233/10000000000) (-138209167/625000000) hp9 hs9 (by norm_num)
  have hS9 : (540437403/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (511651321/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-240846829/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1037797/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4352935/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt108.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt108.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt108.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt108.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2234862157/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1149542793/5000000000) := imul_nn (2234862157/10000000000) (1149542793/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (798707/6250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1341964147/10000000000) := imul_nn (798707/6250000) (1341964147/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (69382489/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (830597057/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (398118771/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (167875243/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4116505/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt109.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt109.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt109.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt109.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-350362957/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-644361913/10000000000) := imul_px (-350362957/5000000000) (-644361913/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2355285673/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1206190273/5000000000) := imul_nn (2355285673/10000000000) (1206190273/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1037286823/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (535605263/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (630304643/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (375538249/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (977973/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt110.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2369989303/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2320416607/10000000000) := imul_px (-2369989303/10000000000) (-2320416607/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (185014509/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (23329307/1000000000) := imul_nn (185014509/10000000000) (23329307/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-295415657/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (89402427/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (834134431/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (99716889/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (933165/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt111.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt111.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt111.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt111.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-37624143/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-571502363/5000000000) := imul_px (-37624143/312500000) (-571502363/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1947511651/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-377223379/2000000000) := imul_px (-1947511651/10000000000) (-377223379/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1499388233/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-392697509/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1389026073/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (420511733/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1787023/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt112.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt112.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt112.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt112.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (480914539/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1020847303/10000000000) := imul_nn (480914539/5000000000) (1020847303/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-970250507/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1881020819/10000000000) := imul_px (-970250507/5000000000) (-1881020819/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-107511831/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (47090457/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-551474941/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (110768923/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3432445/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3505843/16777216) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt113.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt113.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt113.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt113.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (404851977/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (32398053/156250000) := imul_nn (404851977/2000000000) (32398053/156250000) hp15 hc15 (by norm_num)
  have hi15 : (-303118287/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-63721503/2500000000) := imul_px (-303118287/10000000000) (-63721503/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (148670073/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2308927677/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-213648307/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-16674083/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-60879929/625000000) (-615587021/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11857481039/10000000000) (-115613353/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (1214555931/400000000) (97194159/31250000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (4383084593/2500000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (30024090447/10000000000) := iadd (4383084593/2500000000) (30024090447/10000000000) (iadd (-12831559903/10000000000) (-1078040433/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20616720743/10000000000) (32036371519/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (431507/312500000) (360531519/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-909354861/2000000000) (-191164509/500000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (6019869851/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5713959/1562500) := isub (6019869851/2500000000) (5713959/1562500) (isub (2532023653/1250000000) (6404512659/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (75/128) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-874747431/10000000000) (-209542527/2500000000) hM hr15 (by norm_num)
  have u2 := imul_px (-4205766233/10000000000) (-3534614347/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-39691513/78125000) (-874556891/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (14035642789/5000000000) (3596183883/1250000000) hT hr15 (by norm_num)
  have v2 := imul_nx (105538739/10000000000) (31969507/2500000000) hM hi15 (by norm_num)
  have hYI := isub (558868151/200000000) (1146557293/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-2471923829/10000000000) (-598449707/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927628173829/10000000000) (-962725200951/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10833930969/5000000000) (1221/512) hT h2s (by norm_num)
  have g1 := imul_py (-399688958337/10000000000) (-24360075057/625000000) hw hr15 (by norm_num)
  have g2 := imul_px (-90358259/1250000000) (-552283491/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-400411824409/10000000000) (-390313484403/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4386138371/10000000000) (123618821/250000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (3067314839/625000000) (58429935003/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-6755474579/1250000000) (-5516535573/1250000000) g3 g4 (by norm_num)
  have hPR2 : (17494220463/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (30395939033/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4723634963/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (22352454467/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17494220463/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4723634963/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (37/64) (75/128) (111/8) (3505843/16777216) (17494220463/10000000000) (4723634963/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28385/2048) ≤ t) (h4 : t ≤ (56801/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28385/2048) ≤ t ∧ t ≤ (56801/4096) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (1967498272016761239/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19685726501517966017/2048000000000000000) := imul_nn (1967498272016761239/204800000000000000) (19685726501517966017/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3484791/1048576) (3490697/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1703/512) (2953/1048576) (by norm_num) hx2
  have hc2r : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4912464003/5000000000) := cos_encl2 _ (1703/512) (isub (-9835304299/10000000000) (-4912464003/5000000000) (imul_py (-2457533911/2500000000) (-9830096661/10000000000) pt86.1 hd2.1 (by norm_num)) (imul_nx (-1033731/2000000000) (1033731/2000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-903819139/5000000000) := sin_encl2 _ (1703/512) (iadd (-1863012819/10000000000) (-903819139/5000000000) (imul_py (-458832297/2500000000) (-1835321909/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_nx (-27683631/10000000000) (27683631/10000000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9835304299/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4912464003/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1863012819/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-903819139/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6552441349/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6510175719/10000000000) := imul_px (-6552441349/10000000000) (-6510175719/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-248233951/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-23955479/200000000) := imul_px (-248233951/2000000000) (-23955479/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3447558651/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3489824281/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-248233951/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-23955479/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (3118410981381784753/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62402276608687812199/4096000000000000000) := imul_nn (3118410981381784753/204800000000000000) (62402276608687812199/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (697367/262144) (699625/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5457/2048) (1129/262144) (by norm_num) hx3
  have hc3r : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215928311/2500000000) := cos_encl2 _ (5457/2048) (isub (-4451672601/5000000000) (-2215928311/2500000000) (imul_py (-4441785209/5000000000) (-2220872007/2500000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-308981/156250000) (308981/156250000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4629792849/10000000000) := sin_encl2 _ (5457/2048) (iadd (4553230863/10000000000) (4629792849/10000000000) (imul_nn (1147872641/2500000000) (1147883287/2500000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-38259701/10000000000) (38259701/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4451672601/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2215928311/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4553230863/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4629792849/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4677244813/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4616627557/10000000000) := imul_px (-4677244813/10000000000) (-4616627557/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1185765519/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2432195327/10000000000) := imul_nn (1185765519/5000000000) (2432195327/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-614843081/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-281700819/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1130361283/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1234421377/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (3934996544036162283/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3937145300301071239/204800000000000000) := imul_nn (3934996544036162283/204800000000000000) (3937145300301071239/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (95497/262144) (98295/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (757/2048) (1399/262144) (by norm_num) hx4
  have hc4r : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1868778967/2000000000) := cos_encl2 _ (757/2048) (isub (930520187/1000000000) (1868778967/2000000000) (imul_nn (4662240979/5000000000) (9324614747/10000000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-2410011/1250000000) (2410011/1250000000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (915614377/2500000000) := sin_encl2 _ (757/2048) (iadd (356287957/1000000000) (915614377/2500000000) (imul_nn (722528563/2000000000) (3612694263/10000000000) pt88.2 hd4.1 (by norm_num)) (imul_px (-9952649/2000000000) (9952649/2000000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930520187/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1868778967/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (356287957/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (915614377/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (510696107/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2073617039/5000000000) := imul_nn (510696107/1250000000) (2073617039/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (391082053/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (812780369/5000000000) := imul_nn (391082053/2500000000) (812780369/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1427941347/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1510215401/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (538937899/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (571996423/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (9136779028883089059/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9141768286421986699/409600000000000000) := imul_nn (9136779028883089059/409600000000000000) (9141768286421986699/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3624469/1048576) (3637739/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1773/512) (6635/1048576) (by norm_num) hx5
  have hc5r : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9468090701/10000000000) := cos_encl2 _ (1773/512) (isub (-1188530719/1250000000) (-9468090701/10000000000) (imul_py (-4744131601/5000000000) (-9488073251/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-399651/200000000) (399651/200000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774470581/2500000000) := sin_encl2 _ (1773/512) (iadd (-3218021969/10000000000) (-774470581/2500000000) (imul_py (-1578991879/5000000000) (-631584107/2000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-60038211/10000000000) (60038211/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1188530719/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9468090701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3218021969/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-774470581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4628687/12500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-910308913/2500000000) := imul_px (-4628687/12500000) (-910308913/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1253246233/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-119138271/1000000000) := imul_px (-1253246233/10000000000) (-119138271/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-423533453/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-12416097/200000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (720721631/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (333719881/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (10171818506802365917/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20354745922334660989/819200000000000000) := imul_nn (10171818506802365917/409600000000000000) (20354745922334660989/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6274569/1048576) (6288887/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12269/2048) (7159/1048576) (by norm_num) hx6
  have hc6r : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9595051727/10000000000) := cos_encl2 _ (12269/2048) (isub (4777730253/5000000000) (9595051727/10000000000) (imul_nn (2393786133/2500000000) (9575367701/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-9842013/5000000000) (9842013/5000000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-704417533/2500000000) := sin_encl2 _ (12269/2048) (iadd (-737121547/2500000000) (-704417533/2500000000) (imul_py (-1441555879/5000000000) (-1441522281/5000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-6537443/1000000000) (6537443/1000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4777730253/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9595051727/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-737121547/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-704417533/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3297798877/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3358145373/10000000000) := imul_nn (3297798877/10000000000) (3358145373/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-257983113/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-486219863/5000000000) := imul_px (-257983113/2500000000) (-486219863/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2450731971/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2737340523/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (40951081/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (696159679/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (11046931916181709583/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27632410594135360851/1024000000000000000) := imul_nn (11046931916181709583/409600000000000000) (27632410594135360851/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1926553/1048576) (1942119/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1889/1024) (7783/1048576) (by norm_num) hx7
  have hc7r : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-526728119/2000000000) := cos_encl2 _ (1889/1024) (isub (-69415729/250000000) (-526728119/2000000000) (imul_py (-2705172137/10000000000) (-1352548809/5000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-71457023/10000000000) (71457023/10000000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9647230379/10000000000) := sin_encl2 _ (1889/1024) (iadd (9606807189/10000000000) (9647230379/10000000000) (imul_nn (9626886187/10000000000) (9627151381/10000000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-10039499/5000000000) (10039499/5000000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-69415729/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-526728119/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9606807189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9647230379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-443928911/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-414714643/5000000000) := imul_px (-443928911/5000000000) (-414714643/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1512766633/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3084808399/10000000000) := imul_nn (1512766633/5000000000) (3084808399/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1562874149/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1907911237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (858761019/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1890484039/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (11804989632111120977/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118114359009006974327/4096000000000000000) := imul_nn (11804989632111120977/409600000000000000) (118114359009006974327/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3866963/1048576) (3883693/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7569/2048) (8365/1048576) (by norm_num) hx8
  have hc8r : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4230460379/5000000000) := cos_encl2 _ (7569/2048) (isub (-427257879/500000000) (-4230460379/5000000000) (imul_py (-1062896807/1250000000) (-4251451941/5000000000) pt92.1 hd8.1 (by norm_num)) (imul_nx (-10495781/2500000000) (10495781/2500000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5194699811/10000000000) := sin_encl2 _ (7569/2048) (iadd (-2665267589/5000000000) (-5194699811/10000000000) (imul_py (-210508049/400000000) (-1315633441/2500000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-67833953/10000000000) (67833953/10000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-427257879/500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4230460379/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2665267589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5194699811/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-505354327/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1230772263/5000000000) := imul_px (-505354327/2000000000) (-1230772263/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-788109813/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1511299449/10000000000) := imul_px (-788109813/5000000000) (-1511299449/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-481948743/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-553633289/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (37176489/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2269668629/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (3118410981383101817/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124804553217325241911/4096000000000000000) := imul_nn (3118410981383101817/102400000000000000) (124804553217325241911/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2789265/524288) (2798191/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10913/2048) (4463/524288) (by norm_num) hx9
  have hc9r : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2924524147/5000000000) := cos_encl2 _ (10913/2048) (isub (45679229/80000000) (2924524147/5000000000) (imul_nn (2889685629/5000000000) (5779580661/10000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-69467633/10000000000) (69467633/10000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055585153/5000000000) := sin_encl2 _ (10913/2048) (iadd (-1641972661/2000000000) (-4055585153/5000000000) (imul_py (-4080332321/5000000000) (-8160368969/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-49198663/10000000000) (49198663/10000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (45679229/80000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2924524147/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1641972661/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4055585153/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1548984303/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (161420603/1000000000) := imul_nn (1548984303/10000000000) (161420603/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2265737977/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1100200311/5000000000) := imul_px (-2265737977/10000000000) (-1100200311/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (585086817/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1060572741/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-406913527/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (69268007/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (1307177557292188547/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65394567933602736669/2048000000000000000) := imul_nn (1307177557292188547/40960000000000000) (65394567933602736669/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (521755/1048576) (540133/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1037/2048) (9189/1048576) (by norm_num) hx10
  have hc10r : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8787717619/10000000000) := cos_encl2 _ (1037/2048) (isub (4351190029/5000000000) (8787717619/10000000000) (imul_nn (8744880939/10000000000) (4372608369/5000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-42500881/10000000000) (42500881/10000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (197060057/400000000) := sin_encl2 _ (1037/2048) (iadd (4773041049/10000000000) (197060057/400000000) (imul_nn (1212419531/2500000000) (96997287/200000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-3065483/400000000) (3065483/400000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4351190029/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8787717619/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4773041049/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (197060057/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (277202923/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2280021163/10000000000) := imul_nn (277202923/1250000000) (2280021163/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1216311787/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1278207607/10000000000) := imul_nn (1216311787/10000000000) (1278207607/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2802710201/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (208787119/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (40469913/500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (673737807/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp72 rp73 h1 h2
  have hx11r : (6806425731835516409/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136202849390270937663/4096000000000000000) := imul_nn (6806425731835516409/204800000000000000) (136202849390270937663/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (953441/524288) (962975/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3743/2048) (4767/524288) (by norm_num) hx11
  have hc11r : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2452212807/10000000000) := cos_encl2 _ (3743/2048) (isub (-2628199393/10000000000) (-2452212807/10000000000) (imul_py (-1270129301/5000000000) (-1270076799/5000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-87940791/10000000000) (87940791/10000000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (484753557/500000000) := sin_encl2 _ (3743/2048) (iadd (9648477601/10000000000) (484753557/500000000) (imul_nn (9671574473/10000000000) (2417993567/2500000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-2887109/1250000000) (2887109/1250000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2628199393/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2452212807/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9648477601/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (484753557/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-322431597/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-590515117/10000000000) := imul_px (-322431597/5000000000) (-590515117/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2323441043/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (594703217/2500000000) := imul_nn (2323441043/10000000000) (594703217/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2157847007/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2750078787/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3132839303/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1863144241/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12r : (14106815050841156651/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141145182614658911293/4096000000000000000) := imul_nn (14106815050841156651/409600000000000000) (141145182614658911293/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (24777/8192) (24935/8192) hx12r (by norm_num)
  have hd12 := dtrig _ (3107/1024) (79/8192) (by norm_num) hx12
  have hc12r : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9931566883/10000000000) := cos_encl2 _ (3107/1024) (isub (-9952706239/10000000000) (-9931566883/10000000000) (imul_py (-9942367717/10000000000) (-1988381081/2000000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-5169261/5000000000) (5169261/5000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (23358903/200000000) := sin_encl2 _ (3107/1024) (iadd (244033941/2500000000) (23358903/200000000) (imul_nn (1072015531/10000000000) (1072065383/10000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-95879767/10000000000) (95879767/10000000000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9952706239/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9931566883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (244033941/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (23358903/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-580161239/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2271191113/10000000000) := imul_px (-580161239/2500000000) (-2271191113/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (223226697/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (272326537/10000000000) := imul_nn (223226697/10000000000) (272326537/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-162797949/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (239443837/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1678033/5000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3998615019/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (14561217502303820523/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14569168845322348643/409600000000000000) := imul_nn (14561217502303820523/409600000000000000) (14569168845322348643/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4334571/1048576) (4355093/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4243/1024) (10261/1048576) (by norm_num) hx13
  have hc13r : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5303797817/10000000000) := cos_encl2 _ (4243/1024) (isub (-2734474863/5000000000) (-5303797817/10000000000) (imul_py (-1346625681/2500000000) (-5386244819/10000000000) pt97.1 hd13.1 (by norm_num)) (imul_nx (-41223501/5000000000) (41223501/5000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8372180717/10000000000) := sin_encl2 _ (4243/1024) (iadd (-8478005003/10000000000) (-8372180717/10000000000) (imul_py (-52658091/62500000) (-210622279/250000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-52710443/10000000000) (52710443/10000000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2734474863/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5303797817/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8478005003/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8372180717/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1216754749/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-578299517/5000000000) := imul_px (-1216754749/10000000000) (-578299517/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1886221919/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-912860601/5000000000) := imul_px (-1886221919/10000000000) (-912860601/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-689776349/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-264731/3906250) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1469844081/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2172893817/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp78 rp79 h1 h2
  have hx14r : (187274105752756183/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18737636922440881219/512000000000000000) := imul_nn (187274105752756183/5120000000000000) (18737636922440881219/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5411459/1048576) (5432701/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5295/1024) (10621/1048576) (by norm_num) hx14
  have hc14r : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (903389591/2000000000) := cos_encl2 _ (5295/1024) (isub (2167532593/5000000000) (903389591/2000000000) (imul_nn (1106473261/2500000000) (4426120097/10000000000) pt98.1 hd14.1 (by norm_num)) (imul_nx (-45413929/5000000000) (45413929/5000000000) pt98.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4460920099/5000000000) := sin_encl2 _ (5295/1024) (iadd (-2252991079/2500000000) (-4460920099/5000000000) (imul_py (-280222883/312500000) (-4483336129/5000000000) pt98.2 hd14.1 (by norm_num)) (imul_px (-2241603/500000000) (2241603/500000000) pt98.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2167532593/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (903389591/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2252991079/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4460920099/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (904652401/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (192449121/2000000000) := imul_nn (904652401/10000000000) (192449121/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-959909561/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1861832247/10000000000) := imul_px (-959909561/5000000000) (-1861832247/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-474900297/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (56906849/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-449975041/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (31106157/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp80 rp81 h1 h2
  have hx15r : (15373600991651915467/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600859216690849259/16000000000000000) := imul_nn (15373600991651915467/409600000000000000) (600859216690849259/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3207123/524288) (3217965/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12549/2048) (5421/524288) (by norm_num) hx15
  have hc15r : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2473750657/2500000000) := cos_encl2 _ (12549/2048) (isub (986239757/1000000000) (2473750657/2500000000) (imul_nn (4939218029/5000000000) (493948207/500000000) pt99.1 hd15.1 (by norm_num)) (imul_nx (-2004811/1250000000) (2004811/1250000000) pt99.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-90557599/625000000) := sin_encl2 _ (12549/2048) (iadd (-413324071/2500000000) (-90557599/625000000) (imul_py (-1551150393/10000000000) (-62042699/400000000) pt99.2 hd15.1 (by norm_num)) (imul_px (-102145891/10000000000) (102145891/10000000000) pt99.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (986239757/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2473750657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-413324071/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-90557599/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (395100889/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1012209111/5000000000) := imul_nn (395100889/2000000000) (1012209111/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-169123913/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-3627859/125000000) := imul_px (-169123913/5000000000) (-3627859/125000000) hp15 hs15 (by norm_num)
  have hS15 : (375151037/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2308952467/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-788222867/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (416657/200000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-956050631/10000000000) (-121924087/2000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5465313363/5000000000) (72224531/2500000000) hT hI15 (by norm_num)
  have e3 := icmul (1185302667/400000000) (3036627333/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (8872944659/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (30045551019/10000000000) := iadd (8872944659/5000000000) (30045551019/10000000000) (iadd (-11886677357/10000000000) (-320722311/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2079816833/1000000000) (16009620249/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-4313051/5000000000) (326373531/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-507371739/1000000000) (-10883577/25000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24825225599/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (3710158399/1000000000) := isub (24825225599/10000000000) (3710158399/1000000000) (isub (20471794799/10000000000) (160139333/50000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-838235671/10000000000) (-20063717/250000000) hM hr15 (by norm_num)
  have u2 := imul_px (-938125721/2000000000) (-4022530379/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-1382216069/2500000000) (-4825079059/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27380221519/10000000000) (14036740653/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (117905417/10000000000) (140055741/10000000000) hM hi15 (by norm_num)
  have hYI := isub (13620082889/5000000000) (27955575889/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925515099169/10000000000) (-961669236421/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11910820007/5000000000) (26001434327/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-7796095707/200000000) (-379956370233/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-3435519/39062500) (-86421551/1250000000) hwi hi15 (by norm_num)
  have hZ := iadd (-195342139107/5000000000) (-380647742641/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4705975573/10000000000) (1052755549/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (55820806309/10000000000) (65130129623/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-1208483081/200000000) (-12639257141/2500000000) g3 g4 (by norm_num)
  have hPR2 : (8993980317/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (7673818369/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10511747909/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (23200628721/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8993980317/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10511747909/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (75/128) (19/32) (56801/4096) (1716225/8388608) (8993980317/5000000000) (10511747909/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (75/128) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (56801/4096) ≤ t) (h4 : t ≤ (111/8)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56801/4096) ≤ t ∧ t ≤ (111/8) := ⟨h3, h4⟩
  have hM : (-53/128) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11177257/16777216) := rpow_mid 2 (by norm_num) rp54 rp55 h1 h2
  have hx2r : (19685726501466277107/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (38469668521126287/4000000000000000) := imul_nn (19685726501466277107/2048000000000000000) (38469668521126287/4000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3490555/1048576) (3496197/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (2821/1048576) (by norm_num) hx2
  have hc2r : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4907510523/5000000000) := cos_encl2 _ (6823/2048) (isub (-4912607881/5000000000) (-4907510523/5000000000) (imul_py (-4910068087/5000000000) (-4910050317/5000000000) pt100.1 hd2.1 (by norm_num)) (imul_nx (-1269897/2500000000) (1269897/2500000000) pt100.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-29088671/156250000) := sin_encl2 _ (6823/2048) (iadd (-119657519/625000000) (-29088671/156250000) (imul_py (-1888101041/10000000000) (-1888094207/10000000000) pt100.2 hd2.1 (by norm_num)) (imul_nx (-26419263/10000000000) (26419263/10000000000) pt100.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4912607881/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4907510523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-119657519/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-29088671/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6545720199/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1625902797/2500000000) := imul_px (-6545720199/10000000000) (-1625902797/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-159435611/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-616789813/5000000000) := imul_px (-159435611/1250000000) (-616789813/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3454279801/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (874097203/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-159435611/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-616789813/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4406835/8388608) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (31201138304292188789/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (121945964042258889/8000000000000000) := imul_nn (31201138304292188789/2048000000000000000) (121945964042258889/8000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1399093/524288) (1403595/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (2251/524288) (by norm_num) hx3
  have hc3r : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-890189881/1000000000) := cos_encl2 _ (2737/1024) (isub (-4470386723/5000000000) (-890189881/1000000000) (imul_py (-4460688621/5000000000) (-4460647507/5000000000) pt101.1 hd3.1 (by norm_num)) (imul_px (-4849051/2500000000) (4849051/2500000000) pt101.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (91118773/200000000) := sin_encl2 _ (2737/1024) (iadd (2239645091/5000000000) (91118773/200000000) (imul_nn (1129398399/2500000000) (1129408809/2500000000) pt101.2 hd3.1 (by norm_num)) (imul_nx (-19151707/5000000000) (19151707/5000000000) pt101.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4470386723/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-890189881/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2239645091/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (91118773/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-939381441/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4636516347/10000000000) := imul_px (-939381441/2000000000) (-4636516347/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2333019347/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2393397081/10000000000) := imul_nn (2333019347/10000000000) (2393397081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-310656851/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-228025507/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1057534459/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (231963491/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7446471/16777216) := rpow_mid 4 (by norm_num) rp58 rp59 h1 h2
  have hx4r : (39371453002958966679/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (7693933704220329/400000000000000) := imul_nn (39371453002958966679/2048000000000000000) (7693933704220329/400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (196337/524288) (201999/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (389/1024) (2831/524288) (by norm_num) hx4
  have hc4r : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (581693981/625000000) := cos_encl2 _ (389/1024) (isub (4633461421/5000000000) (581693981/625000000) (imul_nn (9286945573/10000000000) (1857416193/2000000000) pt102.1 hd4.1 (by norm_num)) (imul_px (-20022731/10000000000) (20022731/10000000000) pt102.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3758263879/10000000000) := sin_encl2 _ (389/1024) (iadd (3657914841/10000000000) (3758263879/10000000000) (imul_nn (370806233/1000000000) (370811639/1000000000) pt102.2 hd4.1 (by norm_num)) (imul_px (-50147489/10000000000) (50147489/10000000000) pt102.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4633461421/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (581693981/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3657914841/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3758263879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (813752391/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2065452271/5000000000) := imul_nn (813752391/2000000000) (2065452271/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1606054673/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (834041923/5000000000) := imul_nn (1606054673/10000000000) (834041923/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2826134551/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2990777007/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (665897283/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2827901301/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3266911/8388608) := rpow_mid 5 (by norm_num) rp60 rp61 h1 h2
  have hx5r : (91417682864116318767/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (17864760828028389/800000000000000) := imul_nn (91417682864116318767/4096000000000000000) (17864760828028389/800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (227331/65536) (228157/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (7117/2048) (413/65536) (by norm_num) hx5
  have hc5r : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714095181/5000000000) := cos_encl2 _ (7117/2048) (isub (-9469637271/10000000000) (-4714095181/5000000000) (imul_py (-9449007631/10000000000) (-4724410001/5000000000) pt103.1 hd5.1 (by norm_num)) (imul_nx (-515741/250000000) (515741/250000000) pt103.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642791521/2000000000) := sin_encl2 _ (7117/2048) (iadd (-3333115633/10000000000) (-642791521/2000000000) (imul_py (-3273569121/10000000000) (-3273504117/10000000000) pt103.2 hd5.1 (by norm_num)) (imul_nx (-3721657/625000000) (3721657/625000000) pt103.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9469637271/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714095181/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3333115633/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-642791521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3687913677/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3625890791/10000000000) := imul_px (-3687913677/10000000000) (-3625890791/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-162258627/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1236022909/10000000000) := imul_px (-162258627/1250000000) (-1236022909/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-430889563/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-79389223/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (341380029/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (198984799/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5871811/16777216) := rpow_mid 6 (by norm_num) rp62 rp63 h1 h2
  have hx6r : (101773729611569699921/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (39777060216882579/1600000000000000) := imul_nn (101773729611569699921/4096000000000000000) (39777060216882579/1600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393055/65536) (393953/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (12297/2048) (449/65536) (by norm_num) hx6
  have hc6r : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192654863/200000000) := cos_encl2 _ (12297/2048) (isub (4797404723/5000000000) (192654863/200000000) (imul_nn (9613663481/10000000000) (1922777823/2000000000) pt104.1 hd6.1 (by norm_num)) (imul_nx (-3770807/2000000000) (3770807/2000000000) pt104.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-107440077/400000000) := sin_encl2 _ (12297/2048) (iadd (-2817799797/10000000000) (-107440077/400000000) (imul_py (-550386631/2000000000) (-2751868567/10000000000) pt104.2 hd6.1 (by norm_num)) (imul_px (-32933321/5000000000) (32933321/5000000000) pt104.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4797404723/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (192654863/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2817799797/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-107440077/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3311379059/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3371336889/10000000000) := imul_nn (3311379059/10000000000) (3371336889/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-986193887/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-926998141/10000000000) := imul_px (-986193887/10000000000) (-926998141/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2449599933/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (547244621/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (379326229/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (664880251/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1341175/4194304) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (110529642376437781579/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (53999006636309661/2000000000000000) := imul_nn (110529642376437781579/4096000000000000000) (53999006636309661/2000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (242743/131072) (244681/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (119/64) (969/131072) (by norm_num) hx7
  have hc7r : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-346868749/1250000000) := cos_encl2 _ (119/64) (isub (-1458385709/5000000000) (-346868749/1250000000) (imul_py (-2845899591/10000000000) (-2845821819/10000000000) pt105.1 hd7.1 (by norm_num)) (imul_px (-70871827/10000000000) (70871827/10000000000) pt105.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1921506559/2000000000) := sin_encl2 _ (119/64) (iadd (2391298003/2500000000) (1921506559/2000000000) (imul_nn (1198278927/1250000000) (9586493391/10000000000) pt105.2 hd7.1 (by norm_num)) (imul_nx (-5259851/2500000000) (5259851/2500000000) pt105.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1458385709/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-346868749/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2391298003/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1921506559/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-29145933/312500000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-873932759/10000000000) := imul_px (-29145933/312500000) (-873932759/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (753106783/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1536057329/5000000000) := imul_nn (753106783/2500000000) (1536057329/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1516930077/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (931145173/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3391753361/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3736994909/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4960961/16777216) := rpow_mid 8 (by norm_num) rp66 rp67 h1 h2
  have hx8r : (118114359008903255701/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (230818011126560697/8000000000000000) := imul_nn (118114359008903255701/4096000000000000000) (230818011126560697/8000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3883229/1048576) (3900195/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7601/2048) (8483/1048576) (by norm_num) hx8
  have hc8r : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-67007917/80000000) := cos_encl2 _ (7601/2048) (isub (-8463555103/10000000000) (-67007917/80000000) (imul_py (-2104977533/2500000000) (-2104908649/2500000000) pt106.1 hd8.1 (by norm_num)) (imul_nx (-43644971/10000000000) (43644971/10000000000) pt106.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1331655433/2500000000) := sin_encl2 _ (7601/2048) (iadd (-1365758187/2500000000) (-1331655433/2500000000) (imul_py (-5394915513/10000000000) (-5394738967/10000000000) pt106.2 hd8.1 (by norm_num)) (imul_nx (-13623447/2000000000) (13623447/2000000000) pt106.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8463555103/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-67007917/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1365758187/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1331655433/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2502642083/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1218417711/5000000000) := imul_px (-2502642083/10000000000) (-1218417711/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-161539867/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-96854977/625000000) := imul_px (-161539867/1000000000) (-96854977/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-492856003/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-143636269/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1776354691/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2187315277/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4630135/16777216) := rpow_mid 9 (by norm_num) rp68 rp69 h1 h2
  have hx9r : (31201138304305366621/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (243891928084419321/8000000000000000) := imul_nn (31201138304305366621/1024000000000000000) (243891928084419321/8000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1398977/262144) (1403455/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10947/2048) (2239/262144) (by norm_num) hx9
  have hc9r : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196625961/2000000000) := cos_encl2 _ (10947/2048) (isub (5845170029/10000000000) (1196625961/2000000000) (imul_nn (2957021027/5000000000) (295712889/500000000) pt107.1 hd9.1 (by norm_num)) (imul_nx (-2754881/400000000) (2754881/400000000) pt107.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-125199781/156250000) := sin_encl2 _ (10947/2048) (iadd (-8114108727/10000000000) (-125199781/156250000) (imul_py (-8063594417/10000000000) (-4031650147/5000000000) pt107.2 hd9.1 (by norm_num)) (imul_px (-5051431/1000000000) (5051431/1000000000) pt107.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5845170029/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1196625961/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8114108727/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-125199781/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (396419853/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1651209517/10000000000) := imul_nn (396419853/2500000000) (1651209517/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2239311863/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-434742179/2000000000) := imul_px (-2239311863/10000000000) (-434742179/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (299983703/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1076664441/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-115739293/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6802191/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1088235/4194304) := rpow_mid 10 (by norm_num) rp70 rp71 h1 h2
  have hx10r : (13078913586710164111/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (127793472661219059/4000000000000000) := imul_nn (13078913586710164111/409600000000000000) (127793472661219059/4000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135007/262144) (139681/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (1073/2048) (2337/262144) (by norm_num) hx10
  have hc10r : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8703218529/10000000000) := cos_encl2 _ (1073/2048) (isub (4306837243/5000000000) (8703218529/10000000000) (imul_nn (2164568617/2500000000) (8658618547/10000000000) pt108.1 hd10.1 (by norm_num)) (imul_px (-22299991/5000000000) (22299991/5000000000) pt108.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1016004563/2000000000) := sin_encl2 _ (1073/2048) (iadd (19701767/40000000) (1016004563/2000000000) (imul_nn (62532911/125000000) (1000566337/2000000000) pt108.2 hd10.1 (by norm_num)) (imul_px (-7719113/1000000000) (7719113/1000000000) pt108.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4306837243/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8703218529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (19701767/40000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1016004563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (439003717/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1129048707/5000000000) := imul_nn (439003717/2000000000) (1129048707/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (627573993/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (82377473/625000000) := imul_nn (627573993/5000000000) (82377473/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2794985991/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (666952371/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (396095407/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (26632879/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2058255/8388608) := rpow_mid 11 (by norm_num) rp72 rp73 h1 h2
  have hx11r : (68101424695083524317/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (266166375280718193/8000000000000000) := imul_nn (68101424695083524317/2048000000000000000) (266166375280718193/8000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (481435/262144) (486245/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (945/512) (2405/262144) (by norm_num) hx11
  have hc11r : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-262615957/1000000000) := cos_encl2 _ (945/512) (isub (-280287091/1000000000) (-262615957/1000000000) (imul_py (-2714572361/10000000000) (-2714458119/10000000000) pt109.1 hd11.1 (by norm_num)) (imul_px (-88298549/10000000000) (88298549/10000000000) pt109.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9649409451/10000000000) := sin_encl2 _ (945/512) (iadd (9599195551/10000000000) (9649409451/10000000000) (imul_nn (481204999/500000000) (4812252511/5000000000) pt109.2 hd11.1 (by norm_num)) (imul_nx (-24904429/10000000000) (24904429/10000000000) pt109.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-280287091/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-262615957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9599195551/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9649409451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-687721141/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-632403077/10000000000) := imul_px (-687721141/10000000000) (-632403077/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1155786739/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1183804587/5000000000) := imul_nn (1155786739/5000000000) (1183804587/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (42145297/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1351179389/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (775941073/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (924813281/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3911897/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12r : (141145182614554965463/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (275824638126567123/8000000000000000) := imul_nn (141145182614554965463/4096000000000000000) (275824638126567123/8000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (797785/262144) (802727/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (1563/512) (2471/262144) (by norm_num) hx12
  have hc12r : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9951739627/10000000000) := cos_encl2 _ (1563/512) (isub (-996891187/1000000000) (-9951739627/10000000000) (imul_py (-4980273501/5000000000) (-1992020899/2000000000) pt110.1 hd12.1 (by norm_num)) (imul_px (-2091217/2500000000) (2091217/2500000000) pt110.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (196260637/2000000000) := sin_encl2 _ (1563/512) (iadd (793485197/10000000000) (196260637/2000000000) (imul_nn (443687239/5000000000) (55463369/625000000) pt110.2 hd12.1 (by norm_num)) (imul_nx (-93889281/10000000000) (93889281/10000000000) pt110.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-996891187/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9951739627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (793485197/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (196260637/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1162211789/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1137902149/5000000000) := imul_px (-1162211789/5000000000) (-1137902149/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (90728711/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (228807747/10000000000) := imul_nn (90728711/5000000000) (228807747/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-27144841/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5331931/125000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1642610857/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3928060871/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3732665/16777216) := rpow_mid 13 (by norm_num) rp76 rp77 h1 h2
  have hx13r : (145691688453119483799/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (28470937867832973/800000000000000) := imul_nn (145691688453119483799/4096000000000000000) (28470937867832973/800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2177541/524288) (2187771/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4263/1024) (5115/524288) (by norm_num) hx13
  have hc13r : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1027494451/2000000000) := cos_encl2 _ (4263/1024) (isub (-41438577/78125000) (-1027494451/2000000000) (imul_py (-522092929/1000000000) (-5220680821/10000000000) pt111.1 hd13.1 (by norm_num)) (imul_nx (-41604283/5000000000) (41604283/5000000000) pt111.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059693039/1250000000) := sin_encl2 _ (4263/1024) (iadd (-8579821903/10000000000) (-1059693039/1250000000) (imul_py (-1066110757/1250000000) (-8528480159/10000000000) pt111.2 hd13.1 (by norm_num)) (imul_nx (-50935847/10000000000) (50935847/10000000000) pt111.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-41438577/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1027494451/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8579821903/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1059693039/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-295021679/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1120328423/10000000000) := imul_px (-295021679/2500000000) (-1120328423/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1908874567/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-924348919/5000000000) := imul_px (-1908874567/10000000000) (-924348919/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-349311361/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-693773943/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1376347147/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2079363033/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3574051/16777216) := rpow_mid 14 (by norm_num) rp78 rp79 h1 h2
  have hx14r : (1873763692242787379/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (36616920448424109/1000000000000000) := imul_nn (1873763692242787379/51200000000000000) (36616920448424109/1000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5432499/1048576) (5453645/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10631/2048) (10573/1048576) (by norm_num) hx14
  have hc14r : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2347122411/5000000000) := cos_encl2 _ (10631/2048) (isub (180599961/400000000) (2347122411/5000000000) (imul_nn (4604504881/10000000000) (2302369483/5000000000) pt112.1 hd14.1 (by norm_num)) (imul_nx (-1398529/156250000) (1398529/156250000) pt112.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8829850703/10000000000) := sin_encl2 _ (10631/2048) (iadd (-8923162953/10000000000) (-8829850703/10000000000) (imul_py (-1775346491/2000000000) (-8876281201/10000000000) pt112.2 hd14.1 (by norm_num)) (imul_px (-23215249/5000000000) (23215249/5000000000) pt112.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180599961/400000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2347122411/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8923162953/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8829850703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (942201451/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (250003791/2500000000) := imul_nn (942201451/10000000000) (250003791/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-475225441/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-921317823/5000000000) := imul_px (-475225441/2500000000) (-921317823/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-455043993/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (306241221/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-524554617/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (236727387/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3360589/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1716225/8388608) := rpow_mid 15 (by norm_num) rp80 rp81 h1 h2
  have hx15r : (153819959472753294071/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (1174193641884549/31250000000000) := imul_nn (153819959472753294071/4096000000000000000) (1174193641884549/31250000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6435763/1048576) (6457421/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12591/2048) (10829/1048576) (by norm_num) hx15
  have hc15r : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4961309521/5000000000) := cos_encl2 _ (12591/2048) (isub (2473560781/2500000000) (4961309521/5000000000) (imul_nn (4954083441/5000000000) (2477173821/2500000000) pt113.1 hd15.1 (by norm_num)) (imul_nx (-6961879/5000000000) (6961879/5000000000) pt113.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-31146003/250000000) := sin_encl2 _ (12591/2048) (iadd (-1450572933/10000000000) (-31146003/250000000) (imul_py (-337060619/2500000000) (-1348170577/10000000000) pt113.2 hd15.1 (by norm_num)) (imul_px (-102330457/10000000000) (102330457/10000000000) pt113.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2473560781/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4961309521/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1450572933/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-31146003/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1981883323/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2030068263/10000000000) := imul_nn (1981883323/10000000000) (2030068263/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-296772663/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-12477507/500000000) := imul_px (-296772663/10000000000) (-12477507/500000000) hp15 hs15 (by norm_num)
  have hS15 : (152683933/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (584077371/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-10266591/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-12822753/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-483689073/5000000000) (-620278477/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1139591601/1000000000) (-3556373/200000000) hT hI15 (by norm_num)
  have e3 := icmul (5945649969/2000000000) (6090204789/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (17364955689/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (14826463409/5000000000) := iadd (17364955689/10000000000) (14826463409/5000000000) (iadd (-3090823539/2500000000) (-798097127/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10586670017/5000000000) (32416294091/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (5209243/10000000000) (340080827/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-890317989/2000000000) (-37432521/100000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (24576511307/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (36862674793/10000000000) := isub (24576511307/10000000000) (36862674793/10000000000) (isub (20833259207/10000000000) (2025692803/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (75/128) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (11/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-840575141/10000000000) (-805140099/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-41177207/100000000) (-3460619507/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-4958295841/10000000000) (-2132879803/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27483631501/10000000000) (563343943/200000000) hT hr15 (by norm_num)
  have v2 := imul_nx (3168117/312500000) (122882431/10000000000) hM hi15 (by norm_num)
  have hYI := isub (2736074907/1000000000) (14032908703/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1229248047/5000000000) (-2380371093/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-963807373047/5000000000) (-1925436974167/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5958662033/2500000000) (333/128) hT h2s (by norm_num)
  have g1 := imul_py (-195659475967/5000000000) (-190799571429/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-96509079/1250000000) (-594793977/10000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-196045512283/5000000000) (-76438787367/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1180937291/2500000000) (2640674733/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (24024653323/5000000000) (3575396009/625000000) hw hi15 (by norm_num)
  have hZI := isub (-2624129349/500000000) (-2138397859/500000000) g3 g4 (by norm_num)
  have hPR2 : (8659776011/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (3000877509/1000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2563008169/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (1434043781/625000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8659776011/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2563008169/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (75/128) (19/32) (111/8) (1716225/8388608) (8659776011/5000000000) (2563008169/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_G4x_c47
end EM

#print axioms EM.RB2_G4x_c47.tile0
#print axioms EM.RB2_G4x_c47.tile1
#print axioms EM.RB2_G4x_c47.tile2
#print axioms EM.RB2_G4x_c47.tile3
#print axioms EM.RB2_G4x_c47.tile4
#print axioms EM.RB2_G4x_c47.tile5
