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
namespace RB2_G4x_c48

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

theorem pt0 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 39 64 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 38 64 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 39 64 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 38 64 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 39 64 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 38 64 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-6293127041/10000000000) ≤ Real.cos (4611/2048) ∧ Real.cos (4611/2048) ≤ (-9833011/15625000)) ∧ ((3885760931/5000000000) ≤ Real.sin (4611/2048) ∧ Real.sin (4611/2048) ≤ (7771521863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (39/64) 39 64 (2882623/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1507899/8388608) :=
  rpow_hi 18 (by norm_num) (19/32) 38 64 (1507899/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9898542121/10000000000) ≤ Real.cos (3071/1024) ∧ Real.cos (3071/1024) ≤ (-247463553/250000000)) ∧ ((1420867301/10000000000) ≤ Real.sin (3071/1024) ∧ Real.sin (3071/1024) ≤ (710433651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (39/64) 39 64 (697299/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2920521/16777216) :=
  rpow_hi 19 (by norm_num) (19/32) 38 64 (2920521/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9861687433/10000000000) ≤ Real.cos (6775/2048) ∧ Real.cos (6775/2048) ≤ (-1232710929/1250000000)) ∧ ((-103590257/625000000) ≤ Real.sin (6775/2048) ∧ Real.sin (6775/2048) ≤ (-1657444111/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (77/128) 77 128 (11056851/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 76 128 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1749051989/2000000000) ≤ Real.cos (5397/2048) ∧ Real.cos (5397/2048) ≤ (-1093157493/1250000000)) ∧ ((4849786439/10000000000) ≤ Real.sin (5397/2048) ∧ Real.sin (5397/2048) ≤ (121244661/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (77/128) 77 128 (4331831/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 76 128 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((9450634049/10000000000) ≤ Real.cos (341/1024) ∧ Real.cos (341/1024) ≤ (189012681/200000000)) ∧ ((1634435381/5000000000) ≤ Real.sin (341/1024) ∧ Real.sin (341/1024) ≤ (3268870763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (77/128) 77 128 (910863/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 76 128 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-4806907781/5000000000) ≤ Real.cos (7005/2048) ∧ Real.cos (7005/2048) ≤ (-9613815561/10000000000)) ∧ ((-1376095051/5000000000) ≤ Real.sin (7005/2048) ∧ Real.sin (7005/2048) ≤ (-2752190101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (77/128) 77 128 (6371557/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 76 128 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (77/128) 77 128 (5709697/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 76 128 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-275436461/1250000000) ≤ Real.cos (459/256) ∧ Real.cos (459/256) ≤ (-2203491687/10000000000)) ∧ ((9754210597/10000000000) ≤ Real.sin (459/256) ∧ Real.sin (459/256) ≤ (4877105299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (77/128) 77 128 (5204037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 76 128 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-548778793/625000000) ≤ Real.cos (233/64) ∧ Real.cos (233/64) ≤ (-8780460687/10000000000)) ∧ ((-149555037/312500000) ≤ Real.sin (233/64) ∧ Real.sin (233/64) ≤ (-4785761183/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (77/128) 77 128 (4802359/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 76 128 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((2647957149/5000000000) ≤ Real.cos (5397/1024) ∧ Real.cos (5397/1024) ≤ (5295914299/10000000000)) ∧ ((-4241264309/5000000000) ≤ Real.sin (5397/1024) ∧ Real.sin (5397/1024) ≤ (-8482528617/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (77/128) 77 128 (1118467/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 76 128 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((1128095129/1250000000) ≤ Real.cos (57/128) ∧ Real.cos (57/128) ≤ (9024761033/10000000000)) ∧ ((4307399251/10000000000) ≤ Real.sin (57/128) ∧ Real.sin (57/128) ≤ (1076849813/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (77/128) 77 128 (4199109/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 76 128 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-1921611151/10000000000) ≤ Real.cos (3613/2048) ∧ Real.cos (3613/2048) ≤ (-38432223/200000000)) ∧ ((9813633913/10000000000) ≤ Real.sin (3613/2048) ∧ Real.sin (3613/2048) ≤ (4906816957/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (77/128) 77 128 (3965125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 76 128 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-197003153/200000000) ≤ Real.cos (6079/2048) ∧ Real.cos (6079/2048) ≤ (-9850157649/10000000000)) ∧ ((172464323/1000000000) ≤ Real.sin (6079/2048) ∧ Real.sin (6079/2048) ≤ (1724643231/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (77/128) 77 128 (3762917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 76 128 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-5945496097/10000000000) ≤ Real.cos (8347/2048) ∧ Real.cos (8347/2048) ≤ (-185796753/312500000)) ∧ ((-8040589293/10000000000) ≤ Real.sin (8347/2048) ∧ Real.sin (8347/2048) ≤ (-2010147323/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (77/128) 77 128 (3586023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 76 128 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((3789720519/10000000000) ≤ Real.cos (10447/2048) ∧ Real.cos (10447/2048) ≤ (94743013/250000000)) ∧ ((-370163247/400000000) ≤ Real.sin (10447/2048) ∧ Real.sin (10447/2048) ≤ (-4627040587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (77/128) 77 128 (3429667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 76 128 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((9742285037/10000000000) ≤ Real.cos (6201/1024) ∧ Real.cos (6201/1024) ≤ (4871142519/5000000000)) ∧ ((-2255633449/10000000000) ≤ Real.sin (6201/1024) ∧ Real.sin (6201/1024) ≤ (-281954181/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (77/128) 77 128 (3290237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 76 128 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 78 128 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((2:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1382107/2097152) :=
  rpow_hi 2 (by norm_num) (77/128) 77 128 (1382107/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 78 128 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((3:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (8663667/16777216) :=
  rpow_hi 3 (by norm_num) (77/128) 77 128 (8663667/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 78 128 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (7286909/16777216) :=
  rpow_hi 4 (by norm_num) (77/128) 77 128 (7286909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 78 128 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((5:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (3185781/8388608) :=
  rpow_hi 5 (by norm_num) (77/128) 77 128 (3185781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 78 128 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((6:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2854851/8388608) :=
  rpow_hi 6 (by norm_num) (77/128) 77 128 (2854851/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 78 128 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((7:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2602021/8388608) :=
  rpow_hi 7 (by norm_num) (77/128) 77 128 (2602021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 78 128 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((8:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1200591/4194304) :=
  rpow_hi 8 (by norm_num) (77/128) 77 128 (1200591/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 78 128 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((9:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (4473873/16777216) :=
  rpow_hi 9 (by norm_num) (77/128) 77 128 (4473873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 78 128 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((10:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (2099557/8388608) :=
  rpow_hi 10 (by norm_num) (77/128) 77 128 (2099557/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 78 128 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((11:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1982565/8388608) :=
  rpow_hi 11 (by norm_num) (77/128) 77 128 (1982565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 78 128 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((12:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1881461/8388608) :=
  rpow_hi 12 (by norm_num) (77/128) 77 128 (1881461/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 78 128 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((13:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (896507/4194304) :=
  rpow_hi 13 (by norm_num) (77/128) 77 128 (896507/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 78 128 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((14:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (428709/2097152) :=
  rpow_hi 14 (by norm_num) (77/128) 77 128 (428709/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 78 128 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((15:ℕ)):ℝ)^(-((77/128):ℝ)) ≤ (1645121/8388608) :=
  rpow_hi 15 (by norm_num) (77/128) 77 128 (1645121/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 40 64 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 39 64 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 15 (by norm_num) (5/8) 40 64 (3087895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((15:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3221363/16777216) :=
  rpow_hi 15 (by norm_num) (39/64) 39 64 (3221363/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 16 (by norm_num) (5/8) 40 64 (1482909/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((16:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3097131/16777216) :=
  rpow_hi 16 (by norm_num) (39/64) 39 64 (3097131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((3932956367/5000000000) ≤ Real.cos (1363/2048) ∧ Real.cos (1363/2048) ≤ (1573182547/2000000000)) ∧ ((246989609/400000000) ≤ Real.sin (1363/2048) ∧ Real.sin (1363/2048) ≤ (3087370113/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((331765049/5000000000) ≤ Real.cos (3081/2048) ∧ Real.cos (3081/2048) ≤ (663530099/10000000000)) ∧ ((4988981053/5000000000) ≤ Real.sin (3081/2048) ∧ Real.sin (3081/2048) ≤ (9977962107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 17 (by norm_num) (5/8) 40 64 (2855545/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((17:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2984801/16777216) :=
  rpow_hi 17 (by norm_num) (39/64) 39 64 (2984801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((-828557931/1250000000) ≤ Real.cos (4701/2048) ∧ Real.cos (4701/2048) ≤ (-6628463447/10000000000)) ∧ ((1497510899/2000000000) ≤ Real.sin (4701/2048) ∧ Real.sin (4701/2048) ≤ (116993039/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 18 (by norm_num) (5/8) 40 64 (1377667/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((18:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (720657/4194304) :=
  rpow_hi 18 (by norm_num) (39/64) 39 64 (720657/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt161 : ((-9951885631/10000000000) ≤ Real.cos (6233/2048) ∧ Real.cos (6233/2048) ≤ (-995188563/1000000000)) ∧ ((489890903/5000000000) ≤ Real.sin (6233/2048) ∧ Real.sin (6233/2048) ≤ (979781807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp162 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 19 (by norm_num) (5/8) 40 64 (2663781/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((19:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2789201/16777216) :=
  rpow_hi 19 (by norm_num) (39/64) 39 64 (2789201/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt164 : ((-9844174017/10000000000) ≤ Real.cos (1699/512) ∧ Real.cos (1699/512) ≤ (-153815219/156250000)) ∧ ((-70339041/400000000) ≤ Real.sin (1699/512) ∧ Real.sin (1699/512) ≤ (-219809503/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-4412282579/5000000000) ≤ Real.cos (5431/2048) ∧ Real.cos (5431/2048) ≤ (-8824565157/10000000000)) ∧ ((2351969907/5000000000) ≤ Real.sin (5431/2048) ∧ Real.sin (5431/2048) ≤ (940787963/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((9379922561/10000000000) ≤ Real.cos (725/2048) ∧ Real.cos (725/2048) ≤ (4689961281/5000000000)) ∧ ((3466562091/10000000000) ≤ Real.sin (725/2048) ∧ Real.sin (725/2048) ≤ (866640523/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((9514232041/10000000000) ≤ Real.cos (12227/2048) ∧ Real.cos (12227/2048) ≤ (4757116021/5000000000)) ∧ ((-615772317/2000000000) ≤ Real.sin (12227/2048) ∧ Real.sin (12227/2048) ≤ (-192428849/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((-2156043091/2500000000) ≤ Real.cos (7521/2048) ∧ Real.cos (7521/2048) ≤ (-8624172363/10000000000)) ∧ ((-5061980941/10000000000) ≤ Real.sin (7521/2048) ∧ Real.sin (7521/2048) ≤ (-253099047/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((5574590043/10000000000) ≤ Real.cos (5431/1024) ∧ Real.cos (5431/1024) ≤ (1393647511/2500000000)) ∧ ((-8302044679/10000000000) ≤ Real.sin (5431/1024) ∧ Real.sin (5431/1024) ≤ (-4151022339/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((8870039417/10000000000) ≤ Real.cos (983/2048) ∧ Real.cos (983/2048) ≤ (4435019709/5000000000)) ∧ ((4617618513/10000000000) ≤ Real.sin (983/2048) ∧ Real.sin (983/2048) ≤ (2308809257/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-2274873919/10000000000) ≤ Real.cos (3687/2048) ∧ Real.cos (3687/2048) ≤ (-1137436959/5000000000)) ∧ ((9737810259/10000000000) ≤ Real.sin (3687/2048) ∧ Real.sin (3687/2048) ≤ (486890513/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-9908023727/10000000000) ≤ Real.cos (1539/512) ∧ Real.cos (1539/512) ≤ (-4954011863/5000000000)) ∧ ((676584407/5000000000) ≤ Real.sin (1539/512) ∧ Real.sin (1539/512) ≤ (270633763/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((-5626954971/10000000000) ≤ Real.cos (8427/2048) ∧ Real.cos (8427/2048) ≤ (-562695497/1000000000)) ∧ ((-8266642473/10000000000) ≤ Real.sin (8427/2048) ∧ Real.sin (8427/2048) ≤ (-1033330309/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((4157108967/10000000000) ≤ Real.cos (10529/2048) ∧ Real.cos (10529/2048) ≤ (519638621/1250000000)) ∧ ((-9094968117/10000000000) ≤ Real.sin (10529/2048) ∧ Real.sin (10529/2048) ≤ (-2273742029/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((9826581831/10000000000) ≤ Real.cos (6243/1024) ∧ Real.cos (6243/1024) ≤ (1228322729/1250000000)) ∧ ((-1854262527/10000000000) ≤ Real.sin (6243/1024) ∧ Real.sin (6243/1024) ≤ (-927131263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((3799881973/5000000000) ≤ Real.cos (1449/2048) ∧ Real.cos (1449/2048) ≤ (7599763947/10000000000)) ∧ ((6499506747/10000000000) ≤ Real.sin (1449/2048) ∧ Real.sin (1449/2048) ≤ (1624876687/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (77/128) 77 128 (3164945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 76 128 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((23430901/1000000000) ≤ Real.cos (3169/2048) ∧ Real.cos (3169/2048) ≤ (234309011/10000000000)) ∧ ((9997254587/10000000000) ≤ Real.sin (3169/2048) ∧ Real.sin (3169/2048) ≤ (2499313647/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-((77/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (77/128) 77 128 (190725/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 76 128 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6551501507/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6469861167/10000000000) := imul_px (-6551501507/10000000000) (-6469861167/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-531652303/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-981978611/10000000000) := imul_px (-531652303/5000000000) (-981978611/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3448498493/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3530138833/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-531652303/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-981978611/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2267029923/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1103525261/2500000000) := imul_px (-2267029923/5000000000) (-1103525261/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (157494881/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (527775883/2000000000) := imul_nn (157494881/625000000) (527775883/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1085561353/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-883962211/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (145661349/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (414225201/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2037396289/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4193026511/10000000000) := imul_nn (2037396289/5000000000) (4193026511/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (318803753/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (348100509/2500000000) := imul_nn (318803753/2500000000) (348100509/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (119569249/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (33090643/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1365914251/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (76232571/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1866970233/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3617680471/10000000000) := imul_px (-1866970233/5000000000) (-3617680471/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1013715289/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-899045529/10000000000) := imul_px (-1013715289/10000000000) (-899045529/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-744709241/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-308616171/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1718113213/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2150257311/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3115417619/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3238199587/10000000000) := imul_nn (3115417619/10000000000) (3238199587/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1283133333/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1161575821/10000000000) := imul_px (-1283133333/10000000000) (-1161575821/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1185354189/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (366197927/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (10874497/250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (98868149/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-649210997/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-21654539/400000000) := imul_px (-649210997/10000000000) (-21654539/400000000) hp7 hc7 (by norm_num)
  have hi7 : (747361923/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (619972319/2000000000) := imul_nn (747361923/2500000000) (619972319/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1721497381/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2388219941/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (856106893/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (817708617/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2617457227/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2493407369/10000000000) := imul_px (-2617457227/10000000000) (-2493407369/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-676394261/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-307522239/2500000000) := imul_px (-676394261/5000000000) (-307522239/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-447979923/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-26296857/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (41432781/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2858454129/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1275607859/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (139863919/1000000000) := imul_nn (1275607859/10000000000) (139863919/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2370238759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-280765207/1250000000) := imul_px (-2370238759/10000000000) (-280765207/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (379648013/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (646725881/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-298599709/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (612332473/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2236231609/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1177183877/5000000000) := imul_nn (2236231609/10000000000) (1177183877/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (188292689/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1058452113/10000000000) := imul_nn (188292689/2000000000) (1058452113/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1307939811/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (911954879/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80357967/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (835392293/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-105175613/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-80278027/2500000000) := imul_px (-105175613/2500000000) (-80278027/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (45677491/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (149081673/625000000) := imul_nn (45677491/200000000) (149081673/625000000) hp11 hs11 (by norm_num)
  have hS11 : (219517717/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (207919213/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1463369143/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2028045677/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-28065527/125000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2141875361/10000000000) := imul_px (-28065527/125000000) (-2141875361/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (3357387/80000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (521208673/10000000000) := imul_nn (3357387/80000000) (521208673/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5006499/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1184832047/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3346411661/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4577300027/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1397467667/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1278050189/10000000000) := imul_px (-1397467667/10000000000) (-1278050189/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-864127801/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-402131097/2500000000) := imul_px (-864127801/5000000000) (-402131097/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1447532657/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-46609071/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1618156059/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2968775639/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (323049289/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (94048219/1250000000) := imul_nn (323049289/5000000000) (94048219/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-395124849/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1867895781/10000000000) := imul_px (-395124849/2000000000) (-1867895781/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-801434079/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (65916761/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-178734093/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (550439929/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (184034593/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (242782239/1250000000) := imul_nn (184034593/1000000000) (242782239/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-285674221/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-471089637/10000000000) := imul_px (-285674221/5000000000) (-471089637/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1038911851/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1300712761/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-232204157/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (629790221/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1475537399/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (198597113/1250000000) := imul_nn (1475537399/10000000000) (198597113/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (523006491/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (579350293/5000000000) := imul_nn (523006491/5000000000) (579350293/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (10057797/40000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2095101213/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (58598177/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1788490807/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (5009829495625741787/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80245101543729554853/2048000000000000000) := imul_nn (5009829495625741787/128000000000000000) (80245101543729554853/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1509715/1048576) (1555117/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (22701/1048576) (by norm_num) hx17
  have hc17r : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1306726349/10000000000) := cos_encl2 _ (2993/2048) (isub (175214087/2000000000) (1306726349/10000000000) (imul_nn (1091270493/10000000000) (1091526291/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-107600029/5000000000) (107600029/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4981940431/5000000000) := sin_encl2 _ (2993/2048) (iadd (1982857939/2000000000) (4981940431/5000000000) (imul_nn (4968960271/5000000000) (1988050003/2000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-23630847/10000000000) (23630847/10000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (175214087/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1306726349/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1982857939/2000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4981940431/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (974123/62500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (121499919/5000000000) := imul_nn (974123/62500000) (121499919/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1763828529/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (926445477/5000000000) := imul_nn (1763828529/10000000000) (926445477/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (267030893/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (554150283/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1881024883/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3641381761/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (2882623/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1507899/8388608) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (2555449930449114919/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4093199964945921519/102400000000000000) := imul_nn (2555449930449114919/64000000000000000) (4093199964945921519/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (292209/131072) (297999/131072) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (2895/131072) (by norm_num) hx18
  have hc18r : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6119941661/10000000000) := cos_encl2 _ (4611/2048) (isub (-32323887/50000000) (-6119941661/10000000000) (imul_py (-6293127041/10000000000) (-314579601/500000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-171650359/10000000000) (171650359/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1977629693/2500000000) := sin_encl2 _ (4611/2048) (iadd (7630629323/10000000000) (1977629693/2500000000) (imul_nn (971203279/1250000000) (7771521863/10000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-138996909/10000000000) (138996909/10000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-32323887/50000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6119941661/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7630629323/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1977629693/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1162079737/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-525757211/5000000000) := imul_px (-1162079737/10000000000) (-525757211/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1311077331/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (7109799/50000000) := imul_nn (1311077331/10000000000) (7109799/50000000) hp18 hs18 (by norm_num)
  have hS18 : (1508229193/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1690843921/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1596051107/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5063341561/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (697299/4194304) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2920521/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (20826016899637574427/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10424418150869557191/256000000000000000) := imul_nn (20826016899637574427/512000000000000000) (10424418150869557191/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1560647/524288) (1584057/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (11705/524288) (by norm_num) hx19
  have hc19r : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1972870733/2000000000) := cos_encl2 _ (3071/1024) (isub (-9930263717/10000000000) (-1972870733/2000000000) (imul_py (-9898542121/10000000000) (-9896075261/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-7930399/2500000000) (7930399/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (20523217/125000000) := sin_encl2 _ (3071/1024) (iadd (599761571/5000000000) (20523217/125000000) (imul_nn (3551283/25000000) (710433651/5000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-110495029/5000000000) (110495029/5000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9930263717/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1972870733/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (599761571/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (20523217/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-216078339/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-327987859/2000000000) := imul_px (-216078339/1250000000) (-327987859/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (99709783/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (11432359/400000000) := imul_nn (99709783/5000000000) (11432359/400000000) hp19 hs19 (by norm_num)
  have hS19 : (-220397519/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1741748547/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (169576089/500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (668643817/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-176896337/2500000000) (89536493/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (11713004663/2500000000) (36988278963/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-4105488441/1250000000) (-6231769321/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (831282861/625000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (21453623907/5000000000) := iadd (831282861/625000000) (21453623907/5000000000) (iadd (5768054163/1250000000) (74066094419/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3048007291/10000000000) (1505479251/625000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1086546203/5000000000) (-264962639/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (1894485877/5000000000) (217214821/400000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-7153564621/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5617947167/2500000000) := isub (-7153564621/10000000000) (5617947167/2500000000) (isub (-107699631/625000000) (13130380211/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (640601287/10000000000) (351127301/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (1377436123/5000000000) (1976310449/5000000000) hT hi19 (by norm_num)
  have hY := iadd (3395473533/10000000000) (9309751/20000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1195309921/500000000) (-11327432259/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-116109897/10000000000) (-77898267/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-23828300153/10000000000) (-22538754621/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957525569201/5000000000) (-382142097473/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25902099609/10000000000) (3781528473/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (313344920959/10000000000) (331040855269/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (258269273/5000000000) (432317911/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (62772291901/2000000000) (331905491091/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1045896181/2000000000) (-4247787097/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-27366940147/5000000000) (-19051652807/5000000000) hw hi19 (by norm_num)
  have hZI := isub (32873824709/10000000000) (50486093197/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6174836687/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (42665236887/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (425999613/1000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (34607368979/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6174836687/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (425999613/1000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (19/32) (39/64) (28323/2048) (2920521/16777216) (6174836687/5000000000) (425999613/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6540412949/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6493305157/10000000000) := imul_px (-6540412949/10000000000) (-6493305157/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1133219801/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-528763953/5000000000) := imul_px (-1133219801/10000000000) (-528763953/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3459587051/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3506694843/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1133219801/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-528763953/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4576065783/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1123723791/2500000000) := imul_px (-4576065783/10000000000) (-1123723791/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (616634041/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2564097103/10000000000) := imul_nn (616634041/2500000000) (2564097103/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-279119683/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-988200321/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1333316363/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1506569197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4089322087/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (6507437/15625000) := imul_nn (4089322087/10000000000) (6507437/15625000) hp4 hc4 (by norm_num)
  have hi4 : (343960883/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (369893337/2500000000) := imul_nn (343960883/2500000000) (369893337/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (594568671/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3176559359/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (541831979/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (597228509/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-742052861/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3637985559/10000000000) := imul_px (-742052861/2000000000) (-3637985559/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-220757751/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-20006959/200000000) := imul_px (-220757751/2000000000) (-20006959/200000000) hp5 hs5 (by norm_num)
  have hS5 : (-14748419/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-2307131/50000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (80268557/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (397158919/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3192875067/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (204345219/625000000) := imul_nn (3192875067/10000000000) (204345219/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-597343659/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-545287429/5000000000) := imul_px (-597343659/5000000000) (-545287429/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2455454117/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (351012163/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (205341911/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (895219737/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-369850497/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-79795421/1250000000) := imul_px (-369850497/5000000000) (-79795421/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (120603811/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3082291747/10000000000) := imul_nn (120603811/400000000) (3082291747/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1715753123/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (135608371/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3425779097/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (994377871/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2576703209/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-49823819/200000000) := imul_px (-2576703209/10000000000) (-49823819/200000000) hp8 hc8 (by norm_num)
  have hi8 : (-1433043673/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1329656571/10000000000) := imul_px (-1433043673/10000000000) (-1329656571/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-430475043/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-160728507/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (31136491/156250000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2647854913/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (687092399/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (147517761/1000000000) := imul_nn (687092399/5000000000) (147517761/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-116259071/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2238035637/10000000000) := imul_px (-116259071/500000000) (-2238035637/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (64154339/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (288430149/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-83111499/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (102454819/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (559908527/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (579729247/2500000000) := imul_nn (559908527/2500000000) (579729247/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1038535513/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1137752791/10000000000) := imul_nn (1038535513/10000000000) (1137752791/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (137643441/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (217039849/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (706089517/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1547572067/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-505711753/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-51488253/1250000000) := imul_px (-505711753/10000000000) (-51488253/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (577677943/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2371629033/10000000000) := imul_nn (577677943/2500000000) (2371629033/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2247157067/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (76518289/250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3016801289/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (39192011/100000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-45201037/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2201537721/10000000000) := imul_px (-45201037/200000000) (-2201537721/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (172437669/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (437090617/10000000000) := imul_nn (172437669/5000000000) (437090617/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-12894783/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (859193839/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3361676627/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4356291717/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1330586643/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-309299287/2500000000) := imul_px (-1330586643/10000000000) (-309299287/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-222323971/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-105851369/625000000) := imul_px (-222323971/1250000000) (-105851369/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-671740713/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-378003309/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1583084859/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2662669813/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (184163881/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (207384581/2500000000) := imul_nn (184163881/2500000000) (207384581/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-30422057/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-187585701/1000000000) := imul_px (-30422057/156250000) (-187585701/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-303412951/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (90307003/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-363926789/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (786812803/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (118816241/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1960769411/10000000000) := imul_nn (118816241/625000000) (1960769411/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-492079201/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-201424347/5000000000) := imul_px (-492079201/10000000000) (-201424347/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (647116977/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1206152213/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-85600599/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (383964109/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-489999337/5000000000) (-515671341/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-2962792217/2500000000) (5315878099/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (356448723/125000000) (5882308233/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (7842365149/5000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (34211747923/10000000000) := iadd (7842365149/5000000000) (34211747923/10000000000) (iadd (-6415583771/5000000000) (2400103379/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3579744949/2000000000) (8349423791/2500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-7799271/500000000) (173876217/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1476237603/2000000000) (-604273041/1000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (23593702721/10000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (40934868599/10000000000) := isub (23593702721/10000000000) (40934868599/10000000000) (isub (17550972311/10000000000) (4194210073/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-398281287/5000000000) (-23670423/312500000) hM hr15 (by norm_num)
  have u2 := imul_px (-1362540397/2000000000) (-5571232207/10000000000) hT hi15 (by norm_num)
  have hY := iadd (-7609264559/10000000000) (-6328685743/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6572719519/2500000000) (6786579087/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (80255013/5000000000) (24988397/1250000000) hM hi15 (by norm_num)
  have hYI := isub (260909709/100000000) (13492903161/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1919208383561/10000000000) (-1914941275119/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25930480957/10000000000) (28122100831/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-376312509183/10000000000) (-45505224809/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1383830091/10000000000) (-522303019/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-188848169637/5000000000) (-36508640451/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4929539639/10000000000) (5514095509/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (9642894897/1250000000) (47220126397/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-17902142631/2000000000) (-71629063667/10000000000) g3 g4 (by norm_num)
  have hPR2 : (16750760173/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (35988122401/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (480175891/500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (27491443907/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16750760173/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (480175891/500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (19/32) (77/128) (14177/1024) (1680297/8388608) (16750760173/10000000000) (480175891/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (77/128) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-51/128) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1382107/2097152) := rpow_mid 2 (by norm_num) rp96 rp97 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-162627283/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1291647439/2000000000) := imul_px (-162627283/250000000) (-1291647439/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-45083993/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-525908293/5000000000) := imul_px (-45083993/400000000) (-525908293/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (87372717/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (708352561/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-45083993/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-525908293/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8663667/16777216) := rpow_mid 3 (by norm_num) rp98 rp99 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-70889963/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4456481093/10000000000) := imul_px (-70889963/156250000) (-4456481093/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (611364191/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (635545929/2500000000) := imul_nn (611364191/2500000000) (635545929/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-130256119/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-57169893/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1318356939/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (149036713/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7286909/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2022635823/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1029974269/2500000000) := imul_nn (2022635823/5000000000) (1029974269/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (170127857/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1463635451/10000000000) := imul_nn (170127857/1250000000) (1463635451/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1501611347/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (801294697/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (535875959/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2954002581/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3185781/8388608) := rpow_mid 5 (by norm_num) rp102 rp103 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3663904561/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3592528703/10000000000) := imul_px (-3663904561/10000000000) (-3592528703/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1089996917/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-987848541/10000000000) := imul_px (-1089996917/10000000000) (-987848541/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-660681867/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-77469983/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (794691439/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (49153851/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2854851/8388608) := rpow_mid 6 (by norm_num) rp104 rp105 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (787123077/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1612037333/5000000000) := imul_nn (787123077/2500000000) (1612037333/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-235616053/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-537707627/5000000000) := imul_px (-235616053/2000000000) (-537707627/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2487810441/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2836724751/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (411302613/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (445369393/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2602021/8388608) := rpow_mid 7 (by norm_num) rp106 rp107 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-9106759/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-157183043/2500000000) := imul_px (-9106759/125000000) (-157183043/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (185600347/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3035787521/10000000000) := imul_nn (185600347/625000000) (3035787521/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1759269721/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2207992579/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (676181633/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3926526307/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1200591/4194304) := rpow_mid 8 (by norm_num) rp108 rp109 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-126759077/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-612761743/2500000000) := imul_px (-126759077/500000000) (-612761743/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-2753811/19531250) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-130822999/1000000000) := imul_px (-2753811/19531250) (-130822999/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-775911819/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-243054393/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1970956933/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2618296317/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4473873/16777216) := rpow_mid 9 (by norm_num) rp110 rp111 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (675398583/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1450071283/10000000000) := imul_nn (675398583/5000000000) (1450071283/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-571402179/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-68748309/312500000) := imul_px (-571402179/2500000000) (-68748309/312500000) hp9 hs9 (by norm_num)
  have hS9 : (574885347/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (120701689/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-314651783/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (418350429/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2099557/8388608) := rpow_mid 10 (by norm_num) rp112 rp113 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2199705759/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1138787579/5000000000) := imul_nn (2199705759/10000000000) (1138787579/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (63751277/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1117468847/10000000000) := imul_nn (63751277/625000000) (1117468847/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1387295553/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (217787003/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (705368649/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (383954819/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1982565/8388608) := rpow_mid 11 (by norm_num) rp114 rp115 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-15510193/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-40426133/1000000000) := imul_px (-15510193/312500000) (-40426133/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2267826547/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2327613629/10000000000) := imul_nn (2267826547/10000000000) (2327613629/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (227826493/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1540165359/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (743298799/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (772686581/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1881461/8388608) := rpow_mid 12 (by norm_num) rp116 rp117 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2216599589/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-134950679/625000000) := imul_px (-2216599589/10000000000) (-134950679/625000000) hp12 hc12 (by norm_num)
  have hi12 : (1352979/40000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (85737403/2000000000) := imul_nn (1352979/40000000) (85737403/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (61665341/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (460559927/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1655719973/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (53651499/125000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (896507/4194304) := rpow_mid 13 (by norm_num) rp118 rp119 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-260837769/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1212652087/10000000000) := imul_px (-260837769/2000000000) (-1212652087/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-871652949/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1660021719/10000000000) := imul_px (-871652949/5000000000) (-1660021719/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-77657719/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-291532233/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (49004189/312500000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2632098201/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (428709/2097152) := rpow_mid 14 (by norm_num) rp120 rp121 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (90202857/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10157631/125000000) := imul_nn (90202857/1250000000) (10157631/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-953640129/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1837577061/10000000000) := imul_px (-953640129/5000000000) (-1837577061/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-65112581/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (521078247/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-33914621/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (39726057/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1645121/8388608) := rpow_mid 15 (by norm_num) rp122 rp123 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (465315597/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1919721891/10000000000) := imul_nn (465315597/2500000000) (1919721891/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-481777821/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-78883063/2000000000) := imul_px (-481777821/10000000000) (-78883063/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (67018087/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1220400069/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-820924031/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (16004233/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-194501261/2000000000) (-130894701/2500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-5682734369/5000000000) (173104867/312500000) hT hI15 (by norm_num)
  have e3 := icmul (1395946791/500000000) (5759165673/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (15580960777/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (6762321061/2000000000) := iadd (15580960777/10000000000) (6762321061/2000000000) (iadd (-12337975043/10000000000) (250788847/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9268326553/5000000000) (6758442101/2000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-31883433/2000000000) (327086919/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-1445333463/2000000000) (-236649189/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (3015724489/1250000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (8235658997/2000000000) := isub (3015724489/1250000000) (8235658997/2000000000) (isub (18209566187/10000000000) (3395162767/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (77/128) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (13/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-764889191/10000000000) (-36352781/500000000) hM hr15 (by norm_num)
  have u2 := imul_px (-1667520549/2500000000) (-2727301017/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-7434971387/10000000000) (-3090828827/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25740495417/10000000000) (26578024657/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (77034241/5000000000) (191958351/10000000000) hM hi15 (by norm_num)
  have hYI := isub (12774268533/5000000000) (1056958247/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-606994629/2500000000) (-469970703/2000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-95959625721/500000000) (-957462702989/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2809135437/1000000000) (7571334839/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-184215794149/5000000000) (-356417863397/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1459080481/10000000000) (-553983019/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-369890668779/10000000000) (-71505165887/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5228538131/10000000000) (2906971447/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (236023721/31250000) (5778902423/625000000) hw hi15 (by norm_num)
  have hZI := isub (-87233900637/10000000000) (-34856823913/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4154210361/2500000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (4442854549/1250000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5214592521/5000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (28016728409/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4154210361/2500000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5214592521/5000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (77/128) (39/64) (14177/1024) (1645121/8388608) (4154210361/2500000000) (5214592521/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7073/512) ≤ t) (h4 : t ≤ (28323/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7073/512) ≤ t ∧ t ≤ (28323/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (2451315004046953011/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9816003797512250691/1024000000000000000) := imul_nn (2451315004046953011/256000000000000000) (9816003797512250691/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (431485/131072) (432899/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (707/131072) (by norm_num) hx2
  have hc2r : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4935205331/5000000000) := cos_encl2 _ (6753/2048) (isub (-9887290981/10000000000) (-4935205331/5000000000) (imul_py (-9878922679/10000000000) (-2469694741/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4184151/5000000000) (4184151/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-749052561/5000000000) := sin_encl2 _ (6753/2048) (iadd (-320940231/2000000000) (-749052561/5000000000) (imul_py (-193926803/1250000000) (-1551391853/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-53286731/10000000000) (53286731/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9887290981/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4935205331/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-320940231/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-749052561/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3240464417/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1600041979/2500000000) := imul_px (-3240464417/5000000000) (-1600041979/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-210370141/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-971400751/10000000000) := imul_px (-210370141/2000000000) (-971400751/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1759535583/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (899958021/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-210370141/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-971400751/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3r : (3885242358871474997/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31115995851972058677/2048000000000000000) := imul_nn (3885242358871474997/256000000000000000) (31115995851972058677/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1368557/524288) (1377299/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (4371/524288) (by norm_num) hx3
  have hc3r : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-172432117/200000000) := cos_encl2 _ (5363/2048) (isub (-8705182043/10000000000) (-172432117/200000000) (imul_py (-8663544489/10000000000) (-2165810851/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-20818777/5000000000) (20818777/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1266631147/2500000000) := sin_encl2 _ (5363/2048) (iadd (1230473679/2500000000) (1266631147/2500000000) (imul_nn (1248530717/2500000000) (1248574109/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-9028519/1250000000) (9028519/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8705182043/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-172432117/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1230473679/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1266631147/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-139277909/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4338975793/10000000000) := imul_px (-139277909/312500000) (-4338975793/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (123851533/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1296983699/5000000000) := imul_nn (123851533/500000000) (1296983699/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-468910961/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-739143709/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (285035991/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1622566647/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp128 rp129 h1 h2
  have hx4r : (4902630008097194967/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963200759501192597/102400000000000000) := imul_nn (4902630008097194967/256000000000000000) (1963200759501192597/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (157989/524288) (169179/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (5595/524288) (by norm_num) hx4
  have hc4r : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477496929/500000000) := cos_encl2 _ (639/2048) (isub (2370969629/2500000000) (477496929/500000000) (imul_nn (1903327517/2000000000) (9517179511/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-32759069/10000000000) (32759069/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1585651067/5000000000) := sin_encl2 _ (639/2048) (iadd (741999993/2500000000) (1585651067/5000000000) (imul_nn (1534781827/5000000000) (767434613/2500000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-50781841/5000000000) (50781841/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2370969629/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (477496929/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (741999993/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1585651067/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (124608699/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (102579461/250000000) := imul_nn (124608699/312500000) (102579461/250000000) hp4 hc4 (by norm_num)
  have hi4 : (311972461/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1362565679/10000000000) := imul_nn (311972461/2500000000) (1362565679/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1524828223/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3364034731/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2673069799/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1492566163/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (11383554354639790191/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558410999389622177/204800000000000000) := imul_nn (11383554354639790191/512000000000000000) (4558410999389622177/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3548043/1048576) (3573877/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (12917/1048576) (by norm_num) hx5
  have hc5r : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1929279939/2000000000) := cos_encl2 _ (6955/2048) (isub (-2427284511/2500000000) (-1929279939/2000000000) (imul_py (-967813603/1000000000) (-9677401709/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-15501007/5000000000) (15501007/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2397268801/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2635902143/10000000000) (-2397268801/10000000000) (imul_py (-629170237/2500000000) (-629122499/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-23844239/2000000000) (23844239/2000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2427284511/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1929279939/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2635902143/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2397268801/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3641212071/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-110244989/312500000) := imul_px (-3641212071/10000000000) (-110244989/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-24713519/250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-175343759/2000000000) := imul_px (-24713519/250000000) (-175343759/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-946489/16000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-163804917/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1684529039/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2108413531/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp132 rp133 h1 h2
  have hx6r : (12673114725843426833/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10149600689394281847/409600000000000000) := imul_nn (12673114725843426833/512000000000000000) (10149600689394281847/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3094497/524288) (3108895/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (7199/524288) (by norm_num) hx6
  have hc6r : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4691380931/5000000000) := cos_encl2 _ (3029/512) (isub (46416501/50000000) (4691380931/5000000000) (imul_nn (1166573887/1250000000) (4666735483/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3080681/625000000) (3080681/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3461255719/10000000000) := sin_encl2 _ (3029/512) (iadd (-3717909961/10000000000) (-3461255719/10000000000) (imul_py (-897438011/2500000000) (-897353409/2500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-128157917/10000000000) (128157917/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (46416501/50000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4691380931/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3717909961/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3461255719/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3029407237/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3148799129/10000000000) := imul_nn (3029407237/10000000000) (3148799129/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-311927123/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1129507061/10000000000) := imul_px (-311927123/2500000000) (-1129507061/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (609462903/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (746248553/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (436820547/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (97890647/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp134 rp135 h1 h2
  have hx7r : (13763422484261622667/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13778503287929716473/512000000000000000) := imul_nn (13763422484261622667/512000000000000000) (13778503287929716473/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1833897/1048576) (1864791/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (15447/1048576) (by norm_num) hx7
  have hc7r : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-70881147/400000000) := cos_encl2 _ (903/512) (isub (-2061401551/10000000000) (-70881147/400000000) (imul_py (-479204777/2500000000) (-958305559/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-144582443/10000000000) (144582443/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4921404237/5000000000) := sin_encl2 _ (903/512) (iadd (1957053727/2000000000) (4921404237/5000000000) (imul_nn (4906753039/5000000000) (9814571031/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-28237443/10000000000) (28237443/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2061401551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-70881147/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1957053727/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4921404237/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-629768927/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-131287763/2500000000) := imul_px (-629768927/10000000000) (-131287763/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (144996077/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3007029331/10000000000) := imul_nn (144996077/500000000) (3007029331/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (361616537/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (61496079/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3336742087/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3985935801/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp136 rp137 h1 h2
  have hx8r : (14707890024294866773/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58896022785023230821/2048000000000000000) := imul_nn (14707890024294866773/512000000000000000) (58896022785023230821/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1884083/524288) (1900621/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (8269/524288) (by norm_num) hx8
  have hc8r : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8853477653/10000000000) := cos_encl2 _ (231/64) (isub (-8996821003/10000000000) (-8853477653/10000000000) (imul_py (-22314261/25000000) (-557787141/625000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-71116603/10000000000) (71116603/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4367744003/10000000000) := sin_encl2 _ (231/64) (iadd (-4649854851/10000000000) (-4367744003/10000000000) (imul_py (-2254539919/5000000000) (-563564877/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-140775013/10000000000) (140775013/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8996821003/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8853477653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4649854851/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4367744003/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2533779879/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1206847453/5000000000) := imul_px (-2533779879/10000000000) (-1206847453/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1309541299/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-238152777/2000000000) := imul_px (-1309541299/10000000000) (-238152777/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-362848597/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (23074127/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (506800197/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (698792979/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (3885242358873115933/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62231991703918994853/2048000000000000000) := imul_nn (3885242358873115933/128000000000000000) (62231991703918994853/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1368557/262144) (1377299/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (4371/262144) (by norm_num) hx9
  have hc9r : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5155692143/10000000000) := cos_encl2 _ (5363/1024) (isub (2433206229/5000000000) (5155692143/10000000000) (imul_nn (2505351989/5000000000) (5011400623/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-450911/31250000) (450911/31250000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4284449303/5000000000) := sin_encl2 _ (5363/1024) (iadd (-8737222177/10000000000) (-4284449303/5000000000) (imul_py (-8653661873/10000000000) (-865245891/1000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5222519/625000000) (5222519/625000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2433206229/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5155692143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8737222177/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4284449303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1232557327/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (337859201/2500000000) := imul_nn (1232557327/10000000000) (337859201/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2290246059/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1085158611/5000000000) := imul_px (-2290246059/10000000000) (-1085158611/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (506860133/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (698792529/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-263045271/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (312427347/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (1628618436274026703/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32608058794447814487/1024000000000000000) := imul_nn (1628618436274026703/51200000000000000) (32608058794447814487/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (412115/1048576) (449069/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (18477/1048576) (by norm_num) hx10
  have hc10r : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9238980419/10000000000) := cos_encl2 _ (841/2048) (isub (2274217617/2500000000) (9238980419/10000000000) (imul_nn (366688549/400000000) (4584318581/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-70343257/10000000000) (70343257/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1038391127/2500000000) := sin_encl2 _ (841/2048) (iadd (1914911447/5000000000) (1038391127/2500000000) (imul_nn (199569191/500000000) (1996001791/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-80780463/5000000000) (80780463/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2274217617/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9238980419/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1914911447/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1038391127/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2157206377/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2271168439/10000000000) := imul_nn (2157206377/10000000000) (2271168439/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (908193471/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (127631029/1250000000) := imul_nn (908193471/10000000000) (127631029/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (266406651/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3668753497/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3225741/50000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (822951463/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp142 rp143 h1 h2
  have hx11r : (8480156632248125341/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67915587811493525949/2048000000000000000) := imul_nn (8480156632248125341/256000000000000000) (67915587811493525949/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1792731/1048576) (1831205/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (19237/1048576) (by norm_num) hx11
  have hc11r : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1384381023/10000000000) := cos_encl2 _ (3539/2048) (isub (-218379393/1250000000) (-1384381023/10000000000) (imul_py (-782919919/5000000000) (-1565576329/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-90597653/5000000000) (90597653/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1238171639/1250000000) := sin_encl2 _ (3539/2048) (iadd (9846257749/10000000000) (1238171639/1250000000) (imul_nn (1974996877/2000000000) (2469161619/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-7181659/2500000000) (7181659/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-218379393/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1384381023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9846257749/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (1238171639/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-81046309/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-309303557/10000000000) := imul_px (-81046309/2000000000) (-309303557/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (274985941/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1148794761/5000000000) := imul_nn (274985941/1250000000) (1148794761/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (451766993/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (167972497/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (177814733/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (123234139/312500000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (17575744733943896599/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70380011041970816439/2048000000000000000) := imul_nn (17575744733943896599/512000000000000000) (70380011041970816439/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1526567/524288) (1546457/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (9945/524288) (by norm_num) hx12
  have hc12r : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2434223971/2500000000) := cos_encl2 _ (3001/1024) (isub (-9818083333/10000000000) (-2434223971/2500000000) (imul_py (-9778369191/10000000000) (-4888305013/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-19857071/5000000000) (19857071/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2279161807/10000000000) := sin_encl2 _ (3001/1024) (iadd (381564309/2000000000) (2279161807/10000000000) (imul_nn (418660669/2000000000) (2093680007/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-927409/50000000) (927409/50000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9818083333/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2434223971/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (381564309/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2279161807/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2159737511/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2060306911/10000000000) := imul_px (-2159737511/10000000000) (-2060306911/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (403691069/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (250679847/5000000000) := imul_nn (403691069/10000000000) (250679847/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (49548727/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1299143029/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3248726797/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2222426071/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp146 rp147 h1 h2
  have hx13r : (18141886805318816727/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264706065140840489/204800000000000000) := imul_nn (18141886805318816727/512000000000000000) (7264706065140840489/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1053023/262144) (1063329/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (5153/262144) (by norm_num) hx13
  have hc13r : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6100387549/10000000000) := cos_encl2 _ (8267/2048) (isub (-6408336519/10000000000) (-6100387549/10000000000) (imul_py (-6254966269/10000000000) (-6253757799/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-613481/40000000) (613481/40000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-383890329/500000000) := sin_encl2 _ (8267/2048) (iadd (-317008937/400000000) (-383890329/500000000) (imul_py (-1950567177/2500000000) (-7800761297/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-122954717/10000000000) (122954717/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6408336519/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6100387549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-317008937/400000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-383890329/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-83910523/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-245568399/2000000000) := imul_px (-83910523/625000000) (-245568399/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1660361351/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-772666759/5000000000) := imul_px (-1660361351/10000000000) (-772666759/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-621735457/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (35650517/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (794182723/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (90609957/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp148 rp149 h1 h2
  have hx14r : (233325656154526067/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9343252593339784137/256000000000000000) := imul_nn (233325656154526067/6400000000000000) (9343252593339784137/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5285777/1048576) (5327983/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (21103/1048576) (by norm_num) hx14
  have hc14r : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (72108063/200000000) := cos_encl2 _ (10365/2048) (isub (3226419967/10000000000) (72108063/200000000) (imul_nn (683113127/2000000000) (1708128741/5000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-47286417/2500000000) (47286417/2500000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9327703923/10000000000) := sin_encl2 _ (10365/2048) (iadd (-1183389283/1250000000) (-9327703923/10000000000) (imul_py (-587397547/625000000) (-1879291487/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-8594189/1250000000) (8594189/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3226419967/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (72108063/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1183389283/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9327703923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (619998317/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (721991973/10000000000) := imul_nn (619998317/10000000000) (721991973/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1895815869/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-71697557/400000000) := imul_px (-1895815869/10000000000) (-71697557/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-623472597/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (793293007/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-307450423/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1107079699/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp150 rp151 h1 h2
  have hx15r : (19154039072389289783/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299609788460325057/8000000000000000) := imul_nn (19154039072389289783/512000000000000000) (299609788460325057/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6285157/1048576) (6328475/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (21659/1048576) (by norm_num) hx15
  have hc15r : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9696405011/10000000000) := cos_encl2 _ (6159/1024) (isub (4792370359/5000000000) (9696405011/10000000000) (imul_nn (4819772227/5000000000) (385664051/400000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6850467/1250000000) (6850467/1250000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-61337273/250000000) := sin_encl2 _ (6159/1024) (iadd (-1426181831/5000000000) (-61337273/250000000) (imul_py (-2653210293/10000000000) (-2652644289/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-199153369/10000000000) (199153369/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4792370359/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9696405011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1426181831/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-61337273/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1764099177/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1861789247/10000000000) := imul_nn (1764099177/10000000000) (1861789247/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-109535441/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-451572081/10000000000) := imul_px (-109535441/2000000000) (-451572081/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (57031329/500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1327541127/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-213781907/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (327753809/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp152 rp153 h1 h2
  have hx16r : (9805260016197664733/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19632007595005666587/512000000000000000) := imul_nn (9805260016197664733/256000000000000000) (19632007595005666587/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (78959/131072) (84497/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (2769/131072) (by norm_num) hx16
  have hc16r : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4120774301/5000000000) := cos_encl2 _ (1277/2048) (isub (7993026331/10000000000) (4120774301/5000000000) (imul_nn (101454771/125000000) (8118193253/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-123355349/10000000000) (123355349/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1502647597/2500000000) := sin_encl2 _ (1277/2048) (iadd (5666280849/10000000000) (1502647597/2500000000) (imul_nn (5837784123/10000000000) (2919543557/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-85751637/5000000000) (85751637/5000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7993026331/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4120774301/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5666280849/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1502647597/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (282595889/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1521417837/10000000000) := imul_nn (282595889/2000000000) (1521417837/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1001665457/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1109575381/10000000000) := imul_nn (1001665457/10000000000) (1109575381/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (102144241/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4176500091/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (146537829/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1765082999/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1631445349/10000000000) (-957602259/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (2024339969/10000000000) (24410373917/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (282595889/125000000) (1521417837/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1150028287/500000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (955909141/200000000) := iadd (1150028287/500000000) (955909141/200000000) (iadd (19644731/500000000) (11726385829/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8819167683/2500000000) (57759283241/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-689485547/10000000000) (-10990337/2000000000) hM hI16 (by norm_num)
  have f3 := icmul (1001665457/625000000) (1109575381/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17578416321/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (10605530369/2500000000) := isub (17578416321/10000000000) (10605530369/2500000000) (isub (35331622417/10000000000) (14612192197/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-594303843/10000000000) (-529867291/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (6918730251/5000000000) (767248621/500000000) hT hi16 (by norm_num)
  have hY := iadd (13243156659/10000000000) (14815105129/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (19519538309/10000000000) (21040584667/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-108356971/2500000000) (-187812273/5000000000) hM hi16 (by norm_num)
  have hYI := isub (3979032571/2000000000) (21474012551/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957508479357/5000000000) (-955338153839/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3021911621/1000000000) (3457397461/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-58270819183/2000000000) (-269974634879/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (756736121/2500000000) (1918121553/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-288327151431/10000000000) (-266138391773/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (853979801/2000000000) (5260146167/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-212485567159/10000000000) (-19138584569/1000000000) hw hi16 (by norm_num)
  have hZI := isub (39131148939/2000000000) (108872856663/5000000000) g3 g4 (by norm_num)
  have hPR2 : (14091309261/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (2486733829/625000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7860450381/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (16804316153/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14091309261/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7860450381/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (39/64) (5/8) (28323/2048) (3097131/16777216) (14091309261/10000000000) (7860450381/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28323/2048) ≤ t) (h4 : t ≤ (14177/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28323/2048) ≤ t ∧ t ≤ (14177/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (9816003797486476761/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4913373789405471809/512000000000000000) := imul_nn (9816003797486476761/1024000000000000000) (4913373789405471809/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3463189/1048576) (3474411/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6775/2048) (5611/1048576) (by norm_num) hx2
  have hc2r : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463169287/2500000000) := cos_encl2 _ (6775/2048) (isub (-9870556527/10000000000) (-2463169287/2500000000) (imul_py (-9861687433/10000000000) (-4930773121/5000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-4434547/5000000000) (4434547/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-802324917/5000000000) := sin_encl2 _ (6775/2048) (iadd (-1710214659/10000000000) (-802324917/5000000000) (imul_py (-103590257/625000000) (-1657420381/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-52770547/10000000000) (52770547/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9870556527/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2463169287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1710214659/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-802324917/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6469959721/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3194334579/5000000000) := imul_px (-6469959721/10000000000) (-3194334579/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-44840511/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1040486433/10000000000) := imul_px (-44840511/400000000) (-1040486433/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3530040279/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1805665421/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-44840511/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1040486433/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp126 rp127 h1 h2
  have hx3r : (15557997925960241247/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15575026416460398823/1024000000000000000) := imul_nn (15557997925960241247/1024000000000000000) (15575026416460398823/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688623/262144) (693009/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5397/2048) (2193/262144) (by norm_num) hx3
  have hc3r : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1740876481/2000000000) := cos_encl2 _ (5397/2048) (isub (-878583147/1000000000) (-1740876481/2000000000) (imul_py (-1749051989/2000000000) (-874495393/1000000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-1622861/400000000) (1622861/400000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4922946059/10000000000) := sin_encl2 _ (5397/2048) (iadd (1194114279/2500000000) (4922946059/10000000000) (imul_nn (969923347/2000000000) (121244661/250000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-73159619/10000000000) (73159619/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-878583147/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1740876481/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1194114279/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4922946059/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4498184111/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-13689483/31250000) := imul_px (-4498184111/10000000000) (-13689483/31250000) hp3 hc3 (by norm_num)
  have hi3 : (600959153/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (315057229/1250000000) := imul_nn (600959153/2500000000) (315057229/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-121017979/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-384651859/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1282823837/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1479971399/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp128 rp129 h1 h2
  have hx4r : (19632007594986123717/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (982674757880464903/51200000000000000) := imul_nn (19632007594986123717/1024000000000000000) (982674757880464903/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (337981/1048576) (360387/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (341/1024) (11203/1048576) (by norm_num) hx4
  have hc4r : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9485558709/10000000000) := cos_encl2 _ (341/1024) (isub (9415170003/10000000000) (9485558709/10000000000) (imul_nn (4725047331/5000000000) (189012681/200000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-34924659/10000000000) (34924659/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (421230183/1250000000) := sin_encl2 _ (341/1024) (iadd (3167713493/10000000000) (421230183/1250000000) (imul_nn (1634342097/5000000000) (3268870763/10000000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-100970701/10000000000) (100970701/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9415170003/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9485558709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3167713493/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (421230183/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3958590007/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4075517309/10000000000) := imul_nn (3958590007/10000000000) (4075517309/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1331859007/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (723934543/5000000000) := imul_nn (1331859007/10000000000) (723934543/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (119617847/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3306213591/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (653670711/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (585568097/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (45584109993844588941/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2281700128459085323/102400000000000000) := imul_nn (45584109993844588941/2048000000000000000) (2281700128459085323/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786849/524288) (1799711/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7005/2048) (6431/524288) (by norm_num) hx5
  have hc5r : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4789666759/5000000000) := cos_encl2 _ (7005/2048) (isub (-2411893591/2500000000) (-4789666759/5000000000) (imul_py (-4806907781/5000000000) (-60081827/62500000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-16879401/5000000000) (16879401/5000000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-82314327/312500000) := sin_encl2 _ (7005/2048) (iadd (-2870114693/10000000000) (-82314327/312500000) (imul_py (-1376095051/5000000000) (-550396611/2000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-117924591/10000000000) (117924591/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2411893591/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4789666759/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2870114693/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-82314327/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1809061941/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-700662499/2000000000) := imul_px (-1809061941/5000000000) (-700662499/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1076377349/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-120414561/1250000000) := imul_px (-1076377349/10000000000) (-120414561/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-627677707/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-24637363/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (307661099/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1964523997/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp132 rp133 h1 h2
  have hx6r : (50748003446919748083/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5080354799051750653/204800000000000000) := imul_nn (50748003446919748083/2048000000000000000) (5080354799051750653/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6217783/1048576) (6246345/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3043/512) (14281/1048576) (by norm_num) hx6
  have hc6r : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4736761837/5000000000) := cos_encl2 _ (3043/512) (isub (9381855933/10000000000) (4736761837/5000000000) (imul_nn (47136263/50000000) (9428127007/10000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-45396667/10000000000) (45396667/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64090301/200000000) := sin_encl2 _ (3043/512) (iadd (-108176109/312500000) (-64090301/200000000) (imul_py (-3333229839/10000000000) (-3332920699/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-128405649/10000000000) (128405649/10000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9381855933/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4736761837/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-108176109/312500000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-64090301/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3061568801/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1589629127/5000000000) := imul_nn (3061568801/10000000000) (1589629127/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1161704301/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1045725213/10000000000) := imul_px (-1161704301/10000000000) (-1045725213/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1216945547/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (59643187/200000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (188300597/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (14356231/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp134 rp135 h1 h2
  have hx7r : (55114013151667176417/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6896792045792451027/256000000000000000) := imul_nn (55114013151667176417/2048000000000000000) (6896792045792451027/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1864451/1048576) (1895677/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (459/256) (15613/1048576) (by norm_num) hx7
  have hc7r : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514502497/2500000000) := cos_encl2 _ (459/256) (isub (-18789833/80000000) (-514502497/2500000000) (imul_py (-275436461/1250000000) (-88129897/400000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-145237437/10000000000) (145237437/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4893509983/5000000000) := sin_encl2 _ (459/256) (iadd (2430079989/2500000000) (4893509983/5000000000) (imul_nn (2438282331/2500000000) (4877105299/5000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-4101171/1250000000) (4101171/1250000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-18789833/80000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514502497/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2430079989/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4893509983/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-717548999/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-304951643/5000000000) := imul_px (-717548999/10000000000) (-304951643/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (144033681/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (59799713/200000000) := imul_nn (144033681/500000000) (59799713/200000000) hp7 hs7 (by norm_num)
  have hS7 : (343268419/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (37066501/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1628637407/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1954392217/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp136 rp137 h1 h2
  have hx8r : (58896022784971513023/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29480242736407666679/1024000000000000000) := imul_nn (58896022784971513023/2048000000000000000) (29480242736407666679/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3800759/1048576) (3834185/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (233/64) (16713/1048576) (by norm_num) hx8
  have hc8r : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8703066281/10000000000) := cos_encl2 _ (233/64) (isub (-4428369891/5000000000) (-8703066281/10000000000) (imul_py (-548778793/625000000) (-70234763/80000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-38139547/5000000000) (38139547/5000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4645203639/10000000000) := sin_encl2 _ (233/64) (iadd (-492571083/1000000000) (-4645203639/10000000000) (imul_py (-149555037/312500000) (-957030657/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-69974823/5000000000) (69974823/5000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4428369891/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8703066281/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-492571083/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4645203639/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-623582181/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2372688741/10000000000) := imul_px (-623582181/2500000000) (-2372688741/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1387230777/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-633203403/5000000000) := imul_px (-1387230777/10000000000) (-633203403/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-777986629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-432677/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1870044037/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (660594407/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp138 rp139 h1 h2
  have hx9r : (15557997925966812183/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31150052832908222647/1024000000000000000) := imul_nn (15557997925966812183/512000000000000000) (31150052832908222647/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5508985/1048576) (5544071/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5397/1024) (17543/1048576) (by norm_num) hx9
  have hc9r : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (271891481/500000000) := cos_encl2 _ (5397/1024) (isub (1030651561/2000000000) (271891481/500000000) (imul_nn (2647586563/5000000000) (5295914299/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-141915321/10000000000) (141915321/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1049092399/1250000000) := sin_encl2 _ (5397/1024) (iadd (-8571130899/10000000000) (-1049092399/1250000000) (imul_py (-4241264309/5000000000) (-8481341473/10000000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-88602281/10000000000) (88602281/10000000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1030651561/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (271891481/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8571130899/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1049092399/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (326302267/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (285078429/2000000000) := imul_nn (326302267/2500000000) (285078429/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2246709351/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2125699841/10000000000) := imul_px (-2246709351/10000000000) (-2125699841/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (527222439/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (356239867/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-188332657/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (516677787/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp140 rp141 h1 h2
  have hx10r : (6521611758884385453/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16321874431694618013/512000000000000000) := imul_nn (6521611758884385453/204800000000000000) (16321874431694618013/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (448661/1048576) (485227/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (57/128) (18283/1048576) (by norm_num) hx10
  have hc10r : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1819972993/2000000000) := cos_encl2 _ (57/128) (isub (2237071317/2500000000) (1819972993/2000000000) (imul_nn (22558473/25000000) (9024761033/10000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-18775983/2500000000) (18775983/2500000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2232377617/5000000000) := sin_encl2 _ (57/128) (iadd (4149388511/10000000000) (2232377617/5000000000) (imul_nn (4306744493/10000000000) (1076849813/2500000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-78677991/5000000000) (78677991/5000000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2237071317/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1819972993/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4149388511/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2232377617/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2121971299/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1118485221/5000000000) := imul_nn (2121971299/10000000000) (1118485221/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (491987183/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (3429833/31250000) := imul_nn (491987183/5000000000) (3429833/31250000) hp10 hs10 (by norm_num)
  have hS10 : (1324596869/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (366192991/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (151827263/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1614224347/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp142 rp143 h1 h2
  have hx11r : (33957793905720861591/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33994961282475151551/1024000000000000000) := imul_nn (33957793905720861591/1024000000000000000) (33994961282475151551/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (915395/524288) (934461/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3613/2048) (9533/524288) (by norm_num) hx11
  have hc11r : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-871427299/5000000000) := cos_encl2 _ (3613/2048) (isub (-16406641/78125000) (-871427299/5000000000) (imul_py (-1921611151/10000000000) (-384258699/2000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-178438897/10000000000) (178438897/10000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924287049/5000000000) := sin_encl2 _ (3613/2048) (iadd (9777071473/10000000000) (4924287049/5000000000) (imul_nn (9812011657/10000000000) (4906816957/5000000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-4367523/1250000000) (4367523/1250000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-16406641/78125000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-871427299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9777071473/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4924287049/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-243557357/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-24337191/625000000) := imul_px (-243557357/5000000000) (-24337191/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2184429673/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2284414771/10000000000) := imul_nn (2184429673/10000000000) (2284414771/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (135129939/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1636267427/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (111669549/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1949319559/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp144 rp145 h1 h2
  have hx12r : (70380011041918985349/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35228521574057136061/1024000000000000000) := imul_nn (70380011041918985349/2048000000000000000) (35228521574057136061/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3092575/1048576) (3132321/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6079/2048) (19873/1048576) (by norm_num) hx12
  have hc12r : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815702521/10000000000) := cos_encl2 _ (6079/2048) (isub (-9882843727/10000000000) (-9815702521/10000000000) (imul_py (-197003153/200000000) (-4924194299/5000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-32686077/10000000000) (32686077/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1911327061/10000000000) := sin_encl2 _ (6079/2048) (iadd (76882483/500000000) (1911327061/10000000000) (imul_nn (172433349/1000000000) (1724643231/10000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-18668383/1000000000) (18668383/1000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9882843727/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9815702521/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (76882483/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1911327061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2173983209/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2076982231/10000000000) := imul_px (-2173983209/10000000000) (-2076982231/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (81340867/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (26277817/625000000) := imul_nn (81340867/2500000000) (26277817/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-2380837/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1195552623/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3117102193/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (431908419/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp146 rp147 h1 h2
  have hx13r : (72647060651356545477/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3636328704074487011/102400000000000000) := imul_nn (72647060651356545477/2048000000000000000) (3636328704074487011/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4253301/1048576) (4294027/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8347/2048) (20363/1048576) (by norm_num) hx13
  have hc13r : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-578822941/1000000000) := cos_encl2 _ (8347/2048) (isub (-6101641689/10000000000) (-578822941/1000000000) (imul_py (-5945496097/10000000000) (-2972187501/5000000000) pt87.1 hd13.1 (by norm_num)) (imul_nx (-19518199/1250000000) (19518199/1250000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7923613571/10000000000) := sin_encl2 _ (8347/2048) (iadd (-4078024433/5000000000) (-7923613571/10000000000) (imul_py (-8040589293/10000000000) (-1004884143/1250000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-115459573/10000000000) (115459573/10000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-6101641689/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-578822941/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4078024433/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7923613571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-255662951/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1165013057/10000000000) := imul_px (-255662951/2000000000) (-1165013057/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-427180017/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-63792311/400000000) := imul_px (-427180017/2500000000) (-63792311/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-64510947/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (15269783/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (11267057/80000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (544855283/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp148 rp149 h1 h2
  have hx14r : (934325259333329817/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4676739470246023363/128000000000000000) := imul_nn (934325259333329817/25600000000000000) (4676739470246023363/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5327857/1048576) (5369871/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10447/2048) (21007/1048576) (by norm_num) hx14
  have hc14r : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993778817/2500000000) := cos_encl2 _ (10447/2048) (isub (180178263/500000000) (993778817/2500000000) (imul_nn (473620001/1250000000) (94743013/250000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-46348687/2500000000) (46348687/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1147037681/1250000000) := sin_encl2 _ (10447/2048) (iadd (-1166250477/1250000000) (-1147037681/1250000000) (imul_py (-370163247/400000000) (-9252224089/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-75922641/10000000000) (75922641/10000000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (180178263/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (993778817/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1166250477/1250000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1147037681/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (346235831/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (796027849/10000000000) := imul_nn (346235831/5000000000) (796027849/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-934179561/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1763344981/10000000000) := imul_px (-934179561/5000000000) (-1763344981/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-298873639/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (165313483/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-459976997/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (480465717/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3087895/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (3221363/16777216) := rpow_mid 15 (by norm_num) rp150 rp151 h1 h2
  have hx15r : (76700105845791298533/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149968858207182443/4000000000000000) := imul_nn (76700105845791298533/2048000000000000000) (149968858207182443/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6328191/1048576) (6371457/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6201/1024) (21633/1048576) (by norm_num) hx15
  have hc15r : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9788820643/10000000000) := cos_encl2 _ (6201/1024) (isub (242341903/250000000) (9788820643/10000000000) (imul_nn (389608469/400000000) (4871142519/5000000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-9307121/2000000000) (9307121/2000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2054161923/10000000000) := sin_encl2 _ (6201/1024) (iadd (-2456624939/10000000000) (-2054161923/10000000000) (imul_py (-2255633449/10000000000) (-2255153413/10000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-20099149/1000000000) (20099149/1000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (242341903/250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9788820643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2456624939/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2054161923/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (446037263/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (939766903/5000000000) := imul_nn (446037263/2500000000) (939766903/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-235846063/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-378074427/10000000000) := imul_px (-235846063/5000000000) (-378074427/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (593200887/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2706101221/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-931669123/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (582857007/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1482909/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3097131/16777216) := rpow_mid 16 (by norm_num) rp152 rp153 h1 h2
  have hx16r : (39264015189985360983/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9826747578801515913/256000000000000000) := imul_nn (39264015189985360983/1024000000000000000) (9826747578801515913/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (675729/1048576) (719983/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1363/2048) (22127/1048576) (by norm_num) hx16
  have hc16r : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1599242361/2000000000) := cos_encl2 _ (1363/2048) (isub (1933465587/2500000000) (1599242361/2000000000) (imul_nn (3932080709/5000000000) (1573182547/2000000000) pt154.1 hd16.1 (by norm_num)) (imul_px (-13029907/1000000000) (13029907/1000000000) pt154.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (99073849/156250000) := sin_encl2 _ (1363/2048) (iadd (1501844833/2500000000) (99073849/156250000) (imul_nn (3086682721/5000000000) (3087370113/5000000000) pt154.2 hd16.1 (by norm_num)) (imul_px (-16598611/1000000000) (16598611/1000000000) pt154.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1933465587/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1599242361/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1501844833/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (99073849/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (170895667/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1476127831/10000000000) := imul_nn (170895667/1250000000) (1476127831/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (530981831/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1170519597/10000000000) := imul_nn (530981831/5000000000) (1170519597/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (255356711/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1045557263/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (130294539/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (438344151/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (2855545/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (2984801/16777216) := rpow_mid 17 (by norm_num) rp156 rp157 h1 h2
  have hx17r : (20061275385919395537/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40166465578697662647/1024000000000000000) := imul_nn (20061275385919395537/512000000000000000) (40166465578697662647/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (777429/524288) (800043/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3081/2048) (11307/524288) (by norm_num) hx17
  have hc17r : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (219679683/2500000000) := cos_encl2 _ (3081/2048) (isub (224093579/5000000000) (219679683/2500000000) (imul_nn (663375791/10000000000) (663530099/10000000000) pt155.1 hd17.1 (by norm_num)) (imul_px (-215188633/10000000000) (215188633/10000000000) pt155.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992272057/10000000000) := sin_encl2 _ (3081/2048) (iadd (4980665867/5000000000) (9992272057/10000000000) (imul_nn (2493910421/2500000000) (9977962107/10000000000) pt155.2 hd17.1 (by norm_num)) (imul_px (-286199/200000000) (286199/200000000) pt155.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (224093579/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (219679683/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4980665867/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992272057/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (19070783/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (19541387/1250000000) := imul_nn (19070783/2500000000) (19541387/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1695455969/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1777705171/10000000000) := imul_nn (1695455969/10000000000) (1777705171/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1314925121/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1084640037/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (456437627/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (141243271/400000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1377667/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (720657/4194304) := rpow_mid 18 (by norm_num) rp159 rp160 h1 h2
  have hx18r : (10232999912358303669/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2048840020585330981/51200000000000000) := imul_nn (10232999912358303669/256000000000000000) (2048840020585330981/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (595989/262144) (607467/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4701/2048) (5739/262144) (by norm_num) hx18
  have hc18r : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1292590669/2000000000) := cos_encl2 _ (4701/2048) (isub (-1698096273/2500000000) (-1292590669/2000000000) (imul_py (-828557931/1250000000) (-6626874989/10000000000) pt158.1 hd18.1 (by norm_num)) (imul_px (-40980411/2500000000) (40980411/2500000000) pt158.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (238520889/312500000) := sin_encl2 _ (4701/2048) (iadd (7340646211/10000000000) (238520889/312500000) (imul_nn (7485760163/10000000000) (116993039/156250000) pt158.2 hd18.1 (by norm_num)) (imul_nx (-4534811/312500000) (4534811/312500000) pt158.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1698096273/2500000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1292590669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7340646211/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (238520889/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-18235221/156250000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1061415379/10000000000) := imul_px (-18235221/156250000) (-1061415379/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1205559497/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (262285993/2000000000) := imul_nn (1205559497/10000000000) (262285993/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (731398049/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3277144769/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (606262001/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (242125587/500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (2663781/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (2789201/16777216) := rpow_mid 19 (by norm_num) rp162 rp163 h1 h2
  have hx19r : (83395345206904428177/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5217913925956915309/128000000000000000) := imul_nn (83395345206904428177/2048000000000000000) (5217913925956915309/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (395977/131072) (401847/131072) hx19r (by norm_num)
  have hd19 := dtrig _ (6233/2048) (2935/131072) (by norm_num) hx19
  have hc19r : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9927451081/10000000000) := cos_encl2 _ (6233/2048) (isub (-9973825173/10000000000) (-9927451081/10000000000) (imul_py (-9951885631/10000000000) (-9949390623/10000000000) pt161.1 hd19.1 (by norm_num)) (imul_px (-10969771/5000000000) (10969771/5000000000) pt161.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1202627147/10000000000) := sin_encl2 _ (6233/2048) (iadd (756690827/10000000000) (1202627147/10000000000) (imul_nn (979536167/10000000000) (979781807/10000000000) pt161.2 hd19.1 (by norm_num)) (imul_nx (-11142267/500000000) (11142267/500000000) pt161.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9973825173/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9927451081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (756690827/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1202627147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1658141801/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-78810917/500000000) := imul_px (-1658141801/10000000000) (-78810917/500000000) hp19 hc19 (by norm_num)
  have hi19 : (120142617/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (49983991/2500000000) := imul_nn (120142617/10000000000) (49983991/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-195345703/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1700926429/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1575726311/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (630305963/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-664424387/10000000000) (19076729/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (21791648587/5000000000) (17452827417/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-31504694219/10000000000) (-1497407423/500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1426772321/1250000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (9984867031/2500000000) := iadd (1426772321/1250000000) (9984867031/2500000000) (iadd (42918872787/10000000000) (8735952073/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-676126961/2500000000) (23548861313/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-393941227/2000000000) (-1181794733/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (2282709723/10000000000) (949695829/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-5321496427/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (929434309/400000000) := isub (-5321496427/10000000000) (929434309/400000000) (isub (-1522713111/10000000000) (3189820931/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (591081877/10000000000) (323855821/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (332304623/2000000000) (21625459/78125000) hT hi19 (by norm_num)
  have hY := iadd (35196953/156250000) (1707885197/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22956519837/10000000000) (-10899226573/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-39049993/5000000000) (-45053481/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-5727866589/2500000000) (-543008829/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959602971077/5000000000) (-1914860708713/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30252227783/10000000000) (34611816407/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (301823856761/10000000000) (159115779871/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (363458181/10000000000) (21625459/312500000) hwi hi19 (by norm_num)
  have hZ := iadd (151093657471/5000000000) (31892357443/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-143478249/250000000) (-38147293/80000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-4796478627/1250000000) (-23005637673/10000000000) hw hi19 (by norm_num)
  have hZI := isub (17266507713/10000000000) (33603417391/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11031676331/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (10052988309/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5614410449/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (34838974313/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11031676331/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5614410449/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (39/64) (5/8) (14177/1024) (2789201/16777216) (11031676331/10000000000) (5614410449/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (77/128)) (h3 : (14177/1024) ≤ t) (h4 : t ≤ (28385/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14177/1024) ≤ t ∧ t ≤ (28385/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-51/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11056851/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (4913373789392570739/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1967498272021927309/204800000000000000) := imul_nn (4913373789392570739/512000000000000000) (1967498272021927309/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (868477/262144) (871299/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (1699/512) (1411/262144) (by norm_num) hx2
  have hc2r : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-196691327/200000000) := cos_encl2 _ (1699/512) (isub (-9853639081/10000000000) (-196691327/200000000) (imul_py (-9844174017/10000000000) (-4922015707/5000000000) pt164.1 hd2.1 (by norm_num)) (imul_nx (-1183133/1250000000) (1183133/1250000000) pt164.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-170546391/1000000000) := sin_encl2 _ (1699/512) (iadd (-362292533/2000000000) (-170546391/1000000000) (imul_py (-70339041/400000000) (-35169011/200000000) pt164.2 hd2.1 (by norm_num)) (imul_nx (-662333/125000000) (662333/125000000) pt164.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9853639081/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-196691327/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-362292533/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-170546391/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6529203137/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3240684711/5000000000) := imul_px (-6529203137/10000000000) (-3240684711/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1200308599/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-561984191/5000000000) := imul_px (-1200308599/10000000000) (-561984191/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3470796863/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1759315289/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1200308599/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-561984191/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4331831/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (7787513208217291253/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6236821962773907323/409600000000000000) := imul_nn (7787513208217291253/512000000000000000) (6236821962773907323/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2771871/1048576) (2789473/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5431/2048) (8801/1048576) (by norm_num) hx3
  have hc3r : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8784772803/10000000000) := cos_encl2 _ (5431/2048) (isub (-4432023339/5000000000) (-8784772803/10000000000) (imul_py (-4412282579/5000000000) (-8824254323/10000000000) pt165.1 hd3.1 (by norm_num)) (imul_px (-493519/125000000) (493519/125000000) pt165.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778006929/10000000000) := sin_encl2 _ (5431/2048) (iadd (462970701/1000000000) (4778006929/10000000000) (imul_nn (1175943531/2500000000) (940787963/2000000000) pt165.2 hd3.1 (by norm_num)) (imul_nx (-37033557/5000000000) (37033557/5000000000) pt165.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4432023339/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8784772803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (462970701/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4778006929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4616803867/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4536408323/10000000000) := imul_px (-4616803867/10000000000) (-4536408323/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2390755217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1244303063/5000000000) := imul_nn (2390755217/10000000000) (1244303063/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-286501751/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-203555549/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (595223309/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (85289859/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (910863/2097152) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (9826747578791733783/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (393499654404133403/20480000000000000) := imul_nn (9826747578791733783/512000000000000000) (393499654404133403/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (22499/65536) (23901/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (725/2048) (701/65536) (by norm_num) hx4
  have hc4r : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (294281323/312500000) := cos_encl2 _ (725/2048) (isub (9342306193/10000000000) (294281323/312500000) (imul_nn (9379385967/10000000000) (4689961281/5000000000) pt166.1 hd4.1 (by norm_num)) (imul_px (-18539887/5000000000) (18539887/5000000000) pt166.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3566893601/10000000000) := sin_encl2 _ (725/2048) (iadd (3366032271/10000000000) (3566893601/10000000000) (imul_nn (173318189/500000000) (866640523/2500000000) pt166.2 hd4.1 (by norm_num)) (imul_px (-100331509/10000000000) (100331509/10000000000) pt166.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9342306193/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (294281323/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3366032271/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3566893601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2028837453/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (41346591/100000000) := imul_nn (2028837453/5000000000) (41346591/100000000) hp4 hc4 (by norm_num)
  have hi4 : (730989993/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (195761461/1250000000) := imul_nn (730989993/5000000000) (195761461/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1455833951/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (623376271/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (663106651/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (366341179/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6371557/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (22817001284565008559/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (913677902889343823/40960000000000000) := imul_nn (22817001284565008559/1024000000000000000) (913677902889343823/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3599353/1048576) (3624967/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7055/2048) (12807/1048576) (by norm_num) hx5
  have hc5r : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9506582403/10000000000) := cos_encl2 _ (7055/2048) (isub (-4790117973/5000000000) (-9506582403/10000000000) (imul_py (-9543765097/10000000000) (-2385763313/2500000000) pt167.1 hd5.1 (by norm_num)) (imul_nx (-36470849/10000000000) (36470849/10000000000) pt167.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2869271429/10000000000) := sin_encl2 _ (7055/2048) (iadd (-620524731/2000000000) (-2869271429/10000000000) (imul_py (-373257363/1250000000) (-149291809/500000000) pt167.2 hd5.1 (by norm_num)) (imul_nx (-116564751/10000000000) (116564751/10000000000) pt167.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4790117973/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9506582403/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-620524731/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2869271429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-736873459/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-902589137/2500000000) := imul_px (-736873459/2000000000) (-902589137/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-74575441/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1089675811/10000000000) := imul_px (-74575441/625000000) (-1089675811/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-772699393/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-493475193/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (364804887/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1841053621/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5709697/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (25401773995232894417/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2034363701362544153/81920000000000000) := imul_nn (25401773995232894417/1024000000000000000) (2034363701362544153/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1561445/262144) (1568667/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12227/2048) (3611/262144) (by norm_num) hx6
  have hc6r : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4778321483/5000000000) := cos_encl2 _ (12227/2048) (isub (2367729617/2500000000) (4778321483/5000000000) (imul_nn (594583087/625000000) (4757116021/5000000000) pt168.1 hd6.1 (by norm_num)) (imul_nx (-10602731/2500000000) (10602731/2500000000) pt168.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1473756077/5000000000) := sin_encl2 _ (12227/2048) (iadd (-50154983/156250000) (-1473756077/5000000000) (imul_py (-615772317/2000000000) (-3078569481/10000000000) pt168.2 hd6.1 (by norm_num)) (imul_px (-131057327/10000000000) (131057327/10000000000) pt168.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2367729617/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4778321483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-50154983/156250000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1473756077/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3223185227/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3298209819/10000000000) := imul_nn (3223185227/10000000000) (3298209819/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-221562867/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-501555243/5000000000) := imul_px (-221562867/2000000000) (-501555243/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1225242917/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1402367313/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (351405213/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (167588627/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5204037/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (27587168183143931083/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2761732979048017527/102400000000000000) := imul_nn (27587168183143931083/1024000000000000000) (2761732979048017527/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (473917/262144) (481731/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (3733/2048) (3907/262144) (by norm_num) hx7
  have hc7r : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7338721/31250000) := cos_encl2 _ (3733/2048) (isub (-527467307/2000000000) (-7338721/31250000) (imul_py (-2493002071/10000000000) (-38948831/156250000) pt169.1 hd7.1 (by norm_num)) (imul_px (-1127613/78125000) (1127613/78125000) pt169.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860709143/5000000000) := sin_encl2 _ (3733/2048) (iadd (602876949/625000000) (4860709143/5000000000) (imul_nn (9683186943/10000000000) (9684262527/10000000000) pt169.2 hd7.1 (by norm_num)) (imul_nx (-37155759/10000000000) (37155759/10000000000) pt169.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-527467307/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-7338721/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (602876949/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4860709143/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-830594059/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-728435051/10000000000) := imul_px (-830594059/10000000000) (-728435051/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2992052029/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (306163137/1000000000) := imul_nn (2992052029/10000000000) (306163137/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (64795671/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (83051983/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1671728621/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (779914901/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4802359/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (29480242736381779477/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11804989632121487179/409600000000000000) := imul_nn (29480242736381779477/1024000000000000000) (11804989632121487179/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (59909/16384) (60427/16384) hx8r (by norm_num)
  have hd8 := dtrig _ (7521/2048) (259/16384) (by norm_num) hx8
  have hc8r : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-427153723/500000000) := cos_encl2 _ (7521/2048) (isub (-8704192693/10000000000) (-427153723/500000000) (imul_py (-2156043091/2500000000) (-8623094789/10000000000) pt170.1 hd8.1 (by norm_num)) (imul_nx (-80020329/10000000000) (80020329/10000000000) pt170.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231254157/2500000000) := sin_encl2 _ (7521/2048) (iadd (-81223637/156250000) (-1231254157/2500000000) (imul_py (-5061980941/10000000000) (-1012269691/2000000000) pt170.2 hd8.1 (by norm_num)) (imul_nx (-136331827/10000000000) (136331827/10000000000) pt170.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8704192693/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-427153723/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-81223637/156250000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1231254157/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2532322479/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2445394427/10000000000) := imul_px (-2532322479/10000000000) (-2445394427/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1512352121/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1409751053/10000000000) := imul_px (-1512352121/10000000000) (-1409751053/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-57026919/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-92273713/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1831105121/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (622455863/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1118467/4194304) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (7787513208220580317/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12473643925542779147/409600000000000000) := imul_nn (7787513208220580317/256000000000000000) (12473643925542779147/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5543743/1048576) (5578945/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5431/1024) (17601/1048576) (by norm_num) hx9
  have hc9r : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (228557801/400000000) := cos_encl2 _ (5431/1024) (isub (5434449721/10000000000) (228557801/400000000) (imul_nn (2786902351/5000000000) (1393647511/2500000000) pt171.1 hd9.1 (by norm_num)) (imul_nx (-139354981/10000000000) (139354981/10000000000) pt171.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4103651069/5000000000) := sin_encl2 _ (5431/1024) (iadd (-8395617639/10000000000) (-4103651069/5000000000) (imul_py (-8302044679/10000000000) (-4150437549/5000000000) pt171.2 hd9.1 (by norm_num)) (imul_px (-584831/62500000) (584831/62500000) pt171.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5434449721/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (228557801/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8395617639/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4103651069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (724584183/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1550082359/10000000000) := imul_nn (724584183/5000000000) (1550082359/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2277568079/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1094293189/5000000000) := imul_px (-2277568079/10000000000) (-1094293189/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (268368831/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1180987507/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-223231479/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (150618537/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4199109/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (3264374886336332047/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6535887786466131513/204800000000000000) := imul_nn (3264374886336332047/102400000000000000) (6535887786466131513/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (242413/524288) (260883/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (983/2048) (9235/524288) (by norm_num) hx10
  have hc10r : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1790275167/2000000000) := cos_encl2 _ (983/2048) (isub (2196831741/2500000000) (1790275167/2000000000) (imul_nn (8868663381/10000000000) (4435019709/5000000000) pt172.1 hd10.1 (by norm_num)) (imul_px (-81336417/10000000000) (81336417/10000000000) pt172.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4773858623/10000000000) := sin_encl2 _ (983/2048) (iadd (4460662059/10000000000) (4773858623/10000000000) (imul_nn (577112771/1250000000) (2308809257/5000000000) pt172.2 hd10.1 (by norm_num)) (imul_px (-156240109/10000000000) (156240109/10000000000) pt172.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2196831741/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1790275167/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4460662059/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (4773858623/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1099674217/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2281077529/10000000000) := imul_nn (1099674217/5000000000) (2281077529/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1116443049/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1216521553/10000000000) := imul_nn (1116443049/10000000000) (1216521553/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (171005381/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (865516259/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (669980091/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1517758627/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3965125/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (16997480641224610909/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13612851463681416051/409600000000000000) := imul_nn (16997480641224610909/512000000000000000) (13612851463681416051/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1868567/1048576) (1906921/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3687/2048) (19177/1048576) (by norm_num) hx11
  have hc11r : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2096402437/10000000000) := cos_encl2 _ (3687/2048) (isub (-2452964957/10000000000) (-2096402437/10000000000) (imul_py (-2274873919/10000000000) (-90979739/400000000) pt173.1 hd11.1 (by norm_num)) (imul_px (-89045519/5000000000) (89045519/5000000000) pt173.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2444853637/2500000000) := sin_encl2 _ (3687/2048) (iadd (2423644363/2500000000) (2444853637/2500000000) (imul_nn (486809087/500000000) (486890513/500000000) pt173.2 hd11.1 (by norm_num)) (imul_nx (-650067/156250000) (650067/156250000) pt173.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2452964957/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2096402437/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2423644363/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2444853637/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-590696973/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-495463473/10000000000) := imul_px (-590696973/10000000000) (-495463473/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1145607573/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (588743691/2500000000) := imul_nn (1145607573/5000000000) (588743691/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2145389123/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2966601563/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2961195237/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3872733391/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3762917/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (35228521574031192151/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (14106815050851545561/409600000000000000) := imul_nn (35228521574031192151/1024000000000000000) (14106815050851545561/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3132015/1048576) (3171729/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1539/512) (19857/1048576) (by norm_num) hx12
  have hc12r : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9880622039/10000000000) := cos_encl2 _ (1539/512) (isub (-1986729767/2000000000) (-9880622039/10000000000) (imul_py (-9908023727/10000000000) (-9906247147/10000000000) pt174.1 hd12.1 (by norm_num)) (imul_px (-6406277/2500000000) (6406277/2500000000) pt174.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (19259977/125000000) := sin_encl2 _ (1539/512) (iadd (291324209/2500000000) (19259977/125000000) (imul_nn (1352926181/10000000000) (270633763/2000000000) pt174.2 hd12.1 (by norm_num)) (imul_nx (-37525869/2000000000) (37525869/2000000000) pt174.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1986729767/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9880622039/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (291324209/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (19259977/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-283958773/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1108049173/5000000000) := imul_px (-283958773/1250000000) (-1108049173/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (261361317/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (7047129/200000000) := imul_nn (261361317/10000000000) (7047129/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-126281061/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (750503217/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1611278277/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4225089841/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3586023/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (36363287040718912023/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1456121750231421511/40960000000000000) := imul_nn (36363287040718912023/1024000000000000000) (1456121750231421511/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4294015/1048576) (4335233/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8427/2048) (20609/1048576) (by norm_num) hx13
  have hc13r : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5463393293/10000000000) := cos_encl2 _ (8427/2048) (isub (-1447357457/2500000000) (-5463393293/10000000000) (imul_py (-5626954971/10000000000) (-112517363/200000000) pt175.1 hd13.1 (by norm_num)) (imul_nx (-162474857/10000000000) (162474857/10000000000) pt175.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4077226047/5000000000) := sin_encl2 _ (8427/2048) (iadd (-2094309047/2500000000) (-4077226047/5000000000) (imul_py (-8266642473/10000000000) (-8265045809/10000000000) pt175.2 hd13.1 (by norm_num)) (imul_nx (-22118743/2000000000) (22118743/2000000000) pt175.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1447357457/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5463393293/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2094309047/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4077226047/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-631251259/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-583882749/5000000000) := imul_px (-631251259/5000000000) (-583882749/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-913413073/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1742962167/10000000000) := imul_px (-913413073/5000000000) (-1742962167/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1388783579/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-417262281/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (174466301/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1241063837/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3429667/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (467673947024277683/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1872741057528861863/51200000000000000) := imul_nn (467673947024277683/12800000000000000) (1872741057528861863/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5369859/1048576) (5411837/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10529/2048) (20989/1048576) (by norm_num) hx14
  have hc14r : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2169579973/5000000000) := cos_encl2 _ (10529/2048) (isub (198711259/500000000) (2169579973/5000000000) (imul_nn (2078138079/5000000000) (519638621/1250000000) pt176.1 hd14.1 (by norm_num)) (imul_nx (-91025489/5000000000) (91025489/5000000000) pt176.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-563120913/625000000) := sin_encl2 _ (10529/2048) (iadd (-9178179597/10000000000) (-563120913/625000000) (imul_py (-9094968117/10000000000) (-1136643261/1250000000) pt176.2 hd14.1 (by norm_num)) (imul_px (-2080287/250000000) (2080287/250000000) pt176.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (198711259/500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2169579973/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9178179597/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-563120913/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (406213669/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (4527541/50000000) := imul_nn (406213669/5000000000) (4527541/50000000) hp14 hc14 (by norm_num)
  have hi14 : (-95766427/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-920923811/5000000000) := imul_px (-95766427/500000000) (-920923811/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-576356241/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (488245919/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-129899533/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (160070013/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3290237/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (38392027701012718967/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (60053128873680943/1600000000000000) := imul_nn (38392027701012718967/1024000000000000000) (60053128873680943/1600000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6371225/1048576) (6414439/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6243/1024) (21607/1048576) (by norm_num) hx15
  have hc15r : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4932395421/5000000000) := cos_encl2 _ (6243/1024) (isub (9786286593/10000000000) (4932395421/5000000000) (imul_nn (9824495603/10000000000) (1228322729/1250000000) pt177.1 hd15.1 (by norm_num)) (imul_nx (-3820901/1000000000) (3820901/1000000000) pt177.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1651381909/10000000000) := sin_encl2 _ (6243/1024) (iadd (-82269979/400000000) (-1651381909/10000000000) (imul_py (-1854262527/10000000000) (-1853868857/10000000000) pt177.2 hd15.1 (by norm_num)) (imul_px (-50621737/2500000000) (50621737/2500000000) pt177.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9786286593/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4932395421/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-82269979/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1651381909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1919222011/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (987993387/5000000000) := imul_nn (1919222011/10000000000) (987993387/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-411981341/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-323858133/10000000000) := imul_px (-411981341/10000000000) (-323858133/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (134286577/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2464232693/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-931579473/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (316421919/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3164945/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp179 rp180 h1 h2
  have hx16r : (19653495157590031517/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (3934996544040079413/102400000000000000) := imul_nn (19653495157590031517/512000000000000000) (3934996544040079413/102400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (719787/1048576) (763989/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1449/2048) (22101/1048576) (by norm_num) hx16
  have hc16r : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3868377533/5000000000) := cos_encl2 _ (1449/2048) (isub (3730542371/5000000000) (3868377533/5000000000) (imul_nn (7598075861/10000000000) (7599763947/10000000000) pt178.1 hd16.1 (by norm_num)) (imul_px (-136991119/10000000000) (136991119/10000000000) pt178.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6659688159/10000000000) := sin_encl2 _ (1449/2048) (iadd (1584470411/2500000000) (6659688159/10000000000) (imul_nn (1299612611/2000000000) (1624876687/2500000000) pt178.2 hd16.1 (by norm_num)) (imul_px (-160181411/10000000000) (160181411/10000000000) pt178.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3730542371/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3868377533/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1584470411/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6659688159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1407499483/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1491464573/10000000000) := imul_nn (1407499483/10000000000) (1491464573/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (29890309/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1283831383/10000000000) := imul_nn (29890309/250000000) (1283831383/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2750365253/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1977848633/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (264032887/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (800126651/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (190725/1048576) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp182 rp183 h1 h2
  have hx17r : (10041616394667911963/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (16084152154212219147/409600000000000000) := imul_nn (10041616394667911963/256000000000000000) (16084152154212219147/409600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (800001/524288) (822527/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (3169/2048) (11263/524288) (by norm_num) hx17
  have hc17r : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (44907471/1000000000) := cos_encl2 _ (3169/2048) (isub (4872311/2500000000) (44907471/1000000000) (imul_nn (234254943/10000000000) (234309011/10000000000) pt181.1 hd17.1 (by norm_num)) (imul_px (-214765699/10000000000) (214765699/10000000000) pt181.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500572031/2500000000) := sin_encl2 _ (3169/2048) (iadd (4994957101/5000000000) (2500572031/2500000000) (imul_nn (4997473869/5000000000) (2499313647/2500000000) pt181.2 hd17.1 (by norm_num)) (imul_px (-78649/156250000) (78649/156250000) pt181.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (4872311/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (44907471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4994957101/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500572031/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (3544889/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (83510279/10000000000) := imul_nn (3544889/10000000000) (83510279/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (908530419/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (930016599/5000000000) := imul_nn (908530419/5000000000) (930016599/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1376955071/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (807841509/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (83243749/400000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (6920573/20000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-820464033/5000000000) (-68578817/625000000) hM hS17 (by norm_num)
  have e2 := imul_nn (28812173573/10000000000) (11989774451/2500000000) hT hI17 (by norm_num)
  have e3 := icmul (60263113/10000000000) (1419674743/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (1361575431/500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (1931260459/400000000) := iadd (1361575431/500000000) (1931260459/400000000) (iadd (27171245507/10000000000) (11715459183/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38127132893/10000000000) (55982864339/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1405741391/10000000000) (-829185781/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (15445017123/5000000000) (15810282183/5000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1833938577/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6624642871/2500000000) := isub (1833938577/2500000000) (6624642871/2500000000) (isub (19478159337/5000000000) (5738860573/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (77/128) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (13/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-33926051/10000000000) (-22069/156250000) hM hr17 (by norm_num)
  have u2 := imul_nn (25156710449/10000000000) (25779805823/10000000000) hT hi17 (by norm_num)
  have hY := iadd (12561392199/5000000000) (25778393407/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24539009/5000000000) (23148821/200000000) hT hr17 (by norm_num)
  have v2 := imul_py (-755638487/10000000000) (-723985177/10000000000) hM hi17 (by norm_num)
  have hYI := isub (154612639/2000000000) (1913079537/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2443847657/10000000000) (-73928833/312500000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923401949407/10000000000) (-1919130258559/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (811214447/312500000) (28152847291/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-16062383343/10000000000) (-340155187/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (4716883209/10000000000) (2618261529/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-5672750067/5000000000) (1139053171/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (575133/625000000) (117552607/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-3577591479/100000000) (-5448713181/156250000) hw hi17 (by norm_num)
  have hZI := isub (21795427857/625000000) (178997126557/5000000000) g3 g4 (by norm_num)
  have hPR2 : (14286696719/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (8935613413/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8088659861/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (27866913677/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14286696719/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8088659861/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (19/32) (77/128) (28385/2048) (97497/524288) (14286696719/10000000000) (8088659861/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_G4x_c48
end EM

#print axioms EM.RB2_G4x_c48.tile0
#print axioms EM.RB2_G4x_c48.tile1
#print axioms EM.RB2_G4x_c48.tile2
#print axioms EM.RB2_G4x_c48.tile3
#print axioms EM.RB2_G4x_c48.tile4
#print axioms EM.RB2_G4x_c48.tile5
